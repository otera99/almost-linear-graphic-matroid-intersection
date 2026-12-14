module

public import GraphicMI.Ram.NodeLayout

/-! The recursive dispatcher has six arguments. The node itself obtains
the two budgets, graph dimensions and addresses of all columns. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM WordRAM.Sep CentroidRoots TrialSetup
open Expr (reg const load bin)

namespace Arg

local infixl:65 " ⊞ " => Expr.bin BinOp.add
local infixl:70 " ⊡ " => Expr.bin BinOp.mul

def slot := reg 3 ⊞ const 3 ⊡ reg 2
def m := load slot
def k := bin .div (reg 1) (const 2)
def l := bin .sub (reg 1) k
def n := load (reg 0)
def hdr := reg 5 ⊞ (const 36 ⊡ m ⊞ const 6)
def cell (i : ℕ) := load (hdr ⊞ const i)
def count := bin .sub (cell 4) (const 1)
def draws := count ⊞ const 1
def seed := hdr ⊞ const 11
def second := seed ⊞ (m ⊞ m)
def mask := second ⊞ draws
def dst := mask ⊞ m ⊞ m
def tmp := seed ⊞ (const 8 ⊡ m ⊞ draws)
def src := reg 3 ⊞ m
def rank := slot ⊞ const 1
def initial := rank ⊞ const 1
def roots := initial ⊞ m

def prepare : List Expr :=
  [n,load (reg 0 ⊞ const 1),load (reg 0 ⊞ const 2),k,l,hdr]

def draw (flip : Bool) : List Expr :=
  [m,n,cell 2,const flip.toNat,load (reg 0 ⊞ const 3),load (reg 0 ⊞ const 4),reg 3,seed,
    initial,const 0,mask,dst,cell 5,reg 6,second,mask]

def solve : List Expr :=
  [m,reg 4,reg 4,load hdr,load rank,load rank,k,l,n,
    src,src ⊞ m,mask,roots,src,src ⊞ m,mask ⊞ m,roots,
    dst,dst ⊞ m,dst ⊞ m ⊞ m,dst ⊞ m ⊞ m ⊞ m,tmp ⊞ const 1,cell 1,
    cell 6,cell 7,cell 8,cell 9,second,count,cell 10,tmp,const 1,reg 3,reg 5]

def call (flip : Bool) := draw flip ++ solve

theorem prepare_size : argsSize prepare ≤ 80 := by decide
theorem call_size (flip : Bool) : argsSize (call flip) ≤ 3000 := by cases flip <;> decide

end Arg

def node (flip : Bool) (init go : ℕ) : Stmt :=
  .seq (.call 6 init Arg.prepare) (.seq (.call 6 go (Arg.call flip)) (.ret (.reg 6)))

def code (Q : Program) (c f : ℕ) :=
  [node false (f+2) (f+10),node true (f+2) (f+10)] ++
    (headerCode (f+2) ++ ScaledTrial.code Q c (f+9))

theorem parts {Q p : Program} {f c : ℕ} (hp : p.HasAt f (code Q c f)) :
    (∀ flip, p.procs[f+Bool.toNat flip]? = some (node flip (f+2) (f+10))) ∧
    p.HasAt (f+2) (headerCode (f+2)) ∧ p.HasAt (f+9) (ScaledTrial.code Q c (f+9)) := by
  have h : p.HasAt (f+2) (headerCode (f+2) ++ ScaledTrial.code Q c (f+9)) := tail_at hp
  refine ⟨?_,head_at h,tail_at h⟩
  intro flip
  cases flip
  · exact hp.head
  · exact hp.get (i := 1) (by simp [code])

structure Regs (z : Place) (k n : ℕ) (st : State) : Prop where
  env : st.regs 0 = z.env
  budget : st.regs 1 = k
  parent : st.regs 2 = z.mp
  labels : st.regs 3 = z.x
  vertices : st.regs 4 = n
  out : st.regs 5 = z.out

variable {z : Place} {k n m N w b A : ℕ} {st : State} {G : LGraph (Fin n) (Fin m)}

structure Limits (z : Place) (k m N b A w : ℕ) : Prop where
  small : 36 < 2^w
  env : z.env+4 < 2^w
  edge : m ≤ z.mp
  graph : z.x+Child.space z.mp < 2^w
  finish : z.finish m N b A+1 < 2^w
  budget : k < 2^w
  rounds : scaledRounds N b A < 2^w

structure Data (z : Place) (m N b A : ℕ) (st : State) : Prop where
  env : Raw.View (config z N b A) st
  size : st.mem z.slot = m

theorem Data.before {M : ℕ} {X : Source G N} {a : Fin M → ℤ} {id : Fin m → Fin M}
    (h : Raw.View (save (w := w) z X a id b A) st) : Data z m N b A st := by
  have h' := h.parts.1.parts.1.parts
  exact ⟨h'.1.parts.1,h'.2.parts.1.parts.2.get⟩

theorem Data.after (h : Raw.View (frame (G := G) (N := N) z b A k) st) :
    Data z m N b A st :=
  ⟨h.parts.1.parts.1.parts.1,h.parts.1.parts.1.parts.2.get⟩

end GraphicMI.Ram.ScaledTrial.Node
