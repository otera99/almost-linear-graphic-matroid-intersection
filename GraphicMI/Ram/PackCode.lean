module

public import GraphicMI.Ram.PackLaunch
public import GraphicMI.Ram.PackingBudget

/-! The weighted split runs once at the root. Verification then recurs
with unit profits. The two calls read disjoint consecutive prefixes. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep ScaledTrial

namespace Arg
open Expr (reg const bin load)
local infixl:65 " ⊞ " => Expr.bin BinOp.add
local infixl:70 " ⊡ " => Expr.bin BinOp.mul

def dst := reg 5 ⊞ const 1
def env := dst ⊞ const 2 ⊡ reg 9
def hdr := env ⊞ const 5 ⊞ reg 0 ⊞ reg 0
def root := hdr ⊞ const 5 ⊞ reg 0
def out := root ⊞ (const 18 ⊡ reg 0 ⊞ const 2)
def first := bin .div (reg 9) (const 2)
def right := bin .sub (reg 9) first

def enter : List Expr :=
  [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9]
def node : List Expr := [hdr,reg 9,reg 0,root,reg 10,out]
def count := load (root ⊞ const 3 ⊡ reg 0)
def verify : List Expr := [env,const 0,reg 12,first,right,out,reg 11,reg 5,dst]

theorem count_size : count.size ≤ 40 := by decide
theorem enter_size : argsSize enter = 10 := rfl
theorem node_size : argsSize node ≤ 100 := by decide
theorem verify_size : argsSize verify ≤ 150 := by decide
end Arg

def body (init split verify : ℕ) : Stmt :=
  .seq (.call 10 init Arg.enter) (.seq (.assign 12 Arg.count)
    (.seq (.call 11 split Arg.node) (.seq (.call 12 verify Arg.verify) (.ret (.reg 12)))))

def code (Q : Program) (c f : ℕ) :=
  [body (f+1) (f+25) (f+20)] ++ (launchCode (f+1) ++ Node.driver Q c (f+19))

theorem parts {Q p : Program} {f c : ℕ} (hp : p.HasAt f (code Q c f)) :
    p.procs[f]? = some (body (f+1) (f+25) (f+20)) ∧
    p.HasAt (f+1) (launchCode (f+1)) ∧ p.HasAt (f+19) (Node.driver Q c (f+19)) := by
  have h : p.HasAt (f+1) (launchCode (f+1) ++ Node.driver Q c (f+19)) := tail_at hp
  exact ⟨hp.head,head_at h,tail_at h⟩

end GraphicMI.Ram.PackTrial
