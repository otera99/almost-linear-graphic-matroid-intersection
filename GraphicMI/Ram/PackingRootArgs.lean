module

public import GraphicMI.Ram.PackingRootLayout

/-! The sampled pair reads the dimensions, both vertex counts and the
two ranks. The verifier reads only the child packet address. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialDraw Normalize
open Child (graph vertices)
open Raw (Addr View)

namespace Arg

open Expr (reg const load bin)

local infixl:65 " ⊞ " => Expr.bin BinOp.add
local infixl:70 " ⊡ " => Expr.bin BinOp.mul

def dim (n : ℕ) := load (reg 7 ⊞ const n)
def work := reg 7 ⊞ const 12
def labels := work ⊞ const 2 ⊞ reg 0
def left := labels ⊞ reg 0
def right := left ⊞ (const 17 ⊡ reg 0 ⊞ const 1)
def rank := left ⊞ const 2 ⊡ reg 0
def rank' := right ⊞ const 2 ⊡ reg 0
def seed := work ⊞ (const 36 ⊡ reg 0 ⊞ const 4)
def count := bin .sub (dim 4) (const 1)
def draws := count ⊞ const 1
def mask := seed ⊞ reg 16 ⊞ draws
def dst := mask ⊞ reg 16 ⊞ reg 16
def tmp := seed ⊞ (const 5 ⊡ reg 16 ⊞ draws)
def out := tmp ⊞ const 1
def chunk := const 18 ⊡ reg 16 ⊞ const 2
def start := out ⊞ (const 2 ⊞ chunk ⊞ chunk)

def entry : List Expr :=
  [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 10,reg 11,reg 12]

def setup : List Expr :=
  [reg 16,reg 8,dim 2,const 1,reg 5,reg 6,labels,seed,
    rank ⊞ const 1,rank' ⊞ const 1,mask,dst,dim 5,dim 11,seed ⊞ reg 16,mask]

def solve : List Expr :=
  [reg 16,load work,load (work ⊞ const 1),load (reg 7),load rank,load rank',reg 11,reg 12,reg 8,
    left,left ⊞ reg 16,mask,rank ⊞ const 1 ⊞ reg 16,
    right,right ⊞ reg 16,mask ⊞ reg 16,rank' ⊞ const 1 ⊞ reg 16,
    dst,dst ⊞ reg 16,const 0,const 0,start,dim 1,dim 6,dim 7,dim 8,dim 9,
    seed ⊞ reg 16,count,dim 10,tmp,const 0,labels,out]

def call := setup ++ solve

def verify : List Expr :=
  [reg 13,const 0,reg 16,reg 11,reg 12,out,reg 17,reg 14,reg 15]

theorem entry_size : argsSize entry = 13 := rfl
theorem call_size : argsSize call ≤ 1800 := by decide
theorem verify_size : argsSize verify ≤ 200 := by decide

end Arg

variable {m n r N b A W k l c env ans dst : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {x : Addr} {st : State}

def Regs (m c N b A k l env ans dst : ℕ) (x : Addr) (st : State) :=
  st.regs = Function.update (argRegs (args x m N b A k l env ans dst)) 16 c

structure Header (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (x : Addr) (N b A k l : ℕ) (st : State) : Prop where
  row : View (Assn.list x.base (TrialParams.output N b A k l)) st
  mod : st.mem (x.base+11) = modulus (scaledAlphabet k l N)
  left : st.mem (work x) = vertices G (live G H)
  right : st.mem (work x+1) = vertices H (live G H)
  rank : st.mem (Normalize.left (work x) m+2*m) =
    (selected (graph G (live G H)) (live G H).card).card
  rank' : st.mem (Normalize.right (work x) m+2*m) =
    (selected (graph H (live G H)) (live G H).card).card

theorem read_header (h : View (header G H x N b A k l) st) : Header G H x N b A k l st := by
  unfold header at h
  obtain ⟨h₄,e₅⟩ := h.parts
  obtain ⟨h₃,e₄⟩ := h₄.parts
  obtain ⟨h₂,e₃⟩ := h₃.parts
  obtain ⟨h₁,e₂⟩ := h₂.parts
  obtain ⟨u,e₁⟩ := h₁.parts
  exact ⟨u,e₁.get,e₂.get,e₃.get,e₄.get,e₅.get⟩

noncomputable def sampleArgs (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (x : Addr) (N b A k l : ℕ) :=
  let S := live G H
  ScaledTrial.Pair.arguments (N := N) (G := graph G S) (H := graph H S)
    (trial x m S.card N b A) (callAddr x m S.card N b A) true b A k l

end GraphicMI.Ram.PackingRoot
