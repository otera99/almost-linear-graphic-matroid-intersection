module

public import GraphicMI.Ram.ArborQuery
public import GraphicMI.Ram.ArborEmit

/-!
# Binary search control flow

The mathematical recursion has a fuel bound, but the program only tests
for adjacent endpoints. Each call reuses immutable compact columns and
the initial unit forest. No lower witness is computed on a rejected path.
-/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM TrialSetup Fresh.Driver

structure Slots where
  x : ℕ
  h : ℕ
  d : ℕ

def Slots.u (a : Slots) (m : ℕ) := a.x+m+m+1

def locate (d m : ℕ) : Slots := ⟨d+(m+m+m+2),d+(m+m+m+2)+(17*m+1),d⟩

def advance (m d : ℕ) := (locate d m).h+29*m

def restart (x : PackTrial.Addr) (base : ℕ) : PackTrial.Addr := {x with base := base}

def vs (x : PackTrial.Addr) (a : Slots) (m N b n l r : ℕ) :=
  args x m N b ++ [a.u m,a.x,n,a.h,a.d,l,r]

namespace Arg
open Expr (reg const bin load)
local infixl:65 " ⊞ " => Expr.bin BinOp.add
local infixl:70 " ⊡ " => Expr.bin BinOp.mul

def query (base k : Expr) := [reg 0,reg 1,reg 2,reg 3,reg 4,base,reg 6,reg 7,reg 8,k,reg 9]
def ask (k : Expr) := query (reg 5) k
def mid := bin .div (reg 14 ⊞ reg 15) (const 2)
def lower := bin .sub (reg 15) (const 1)
def test := bin .lt (reg 14 ⊞ const 1) (reg 15)
def full := [reg 0,reg 5 ⊞ const 1]
def next (l r : Expr) :=
  [reg 0,reg 1,reg 2,reg 3,reg 4,reg 16,reg 6,reg 7,reg 8,reg 9,reg 10,
    reg 11,reg 12,reg 13,l,r]
def upper := query (reg 16) (reg 15)
def emit := [reg 0,reg 11,reg 15,reg 10,reg 5 ⊞ const 1,reg 16 ⊞ const 1,
  reg 12,reg 13,reg 17]
def first := reg 5 ⊞ (reg 0 ⊞ reg 0 ⊞ reg 0 ⊞ const 2)
def point := first ⊞ (const 17 ⊡ reg 0 ⊞ const 1)
def start := [reg 0,reg 1,reg 2,first]
def loop := [reg 0,reg 1,reg 2,reg 3,reg 4,point ⊞ const 29 ⊡ reg 0,reg 6,reg 7,reg 8,
  first ⊞ reg 0 ⊞ reg 0 ⊞ const 1,first,reg 9,point,reg 5,const 0,reg 0]
end Arg

def endBody (ask emit : ℕ) :=
  Stmt.seq (.call 16 ask (Arg.ask Arg.lower))
    (.cond (.load (.reg 5))
      (.seq (.call 17 ask Arg.upper)
        (.cond (.load (.reg 16)) (returning 18 emit Arg.emit) (.ret (.reg 17))))
      (.ret (.reg 16)))

def nextBody (ask scan loop : ℕ) :=
  Stmt.seq (.call 16 ask (Arg.ask Arg.mid))
    (.cond (.load (.reg 5))
      (.seq (.call 17 scan Arg.full)
        (.cond (.bin .eq (.reg 17) (.reg 0))
          (returning 18 loop (Arg.next (.reg 14) Arg.mid))
          (returning 18 loop (Arg.next Arg.mid (.reg 15)))))
      (.ret (.reg 16)))

def searchBody (ask scan emit loop : ℕ) :=
  Stmt.cond Arg.test (nextBody ask scan loop) (endBody ask emit)

def mainBody (init loop : ℕ) :=
  Stmt.seq (.call 9 init Arg.start) (returning 10 loop Arg.loop)

variable {m n k : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}

theorem found_all (B : G.Blocks k S) :
    ColorPath.find B m = m ↔ S.card = m := by
  have hs : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  constructor
  · intro h
    by_contra hn
    obtain ⟨e,he,_⟩ := ColorPath.finds B (by omega)
    omega
  intro h
  have hu := Finset.eq_univ_of_card S (by simpa using h)
  have hi (j : ℕ) (hj : j ≤ m) : ColorPath.find B j = m := by
    induction j with
    | zero => rfl
    | succ i ih =>
      let e : Fin m := ⟨i,hj⟩
      have he : ColorPublisher.atRow B k e ≠ 0 := fun hc =>
        (ColorPath.absent B e).mp hc (hu ▸ Finset.mem_univ _)
      exact (ColorPath.find_step B e).trans ((ite_eq_right he).trans (ih (by omega)))
  exact hi m le_rfl

end GraphicMI.Ram.ArborTrial
