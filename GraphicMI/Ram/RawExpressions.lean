module

public import GraphicMI.Ram.RawHeader
public import WordRAM.Expr

/-! Address arithmetic for the sampled body and final certificate.
Registers 0 through 10 hold the caller's parameters, and register 11
holds the number of surviving labels returned by the prologue. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM Normalize TrialDraw CentroidRoots
open Child (graph vertices)
open Expr (reg const load bin)

namespace Arg

local infixl:65 " ⊞ " => Expr.bin BinOp.add
local infixl:70 " ⊡ " => Expr.bin BinOp.mul

def hdr := reg 7 ⊞ const 1 ⊞ const 3 ⊡ reg 0
def work := hdr ⊞ const 11
def keep := work ⊞ const 2
def labels := keep ⊞ reg 0
def left := labels ⊞ reg 0
def right := left ⊞ (const 17 ⊡ reg 0 ⊞ const 1)
def rank := left ⊞ const 2 ⊡ reg 0
def rank' := right ⊞ const 2 ⊡ reg 0
def costs := work ⊞ (const 36 ⊡ reg 0 ⊞ const 4)
def seed := costs ⊞ const 2 ⊡ reg 0
def count := bin .sub (load (hdr ⊞ const 3)) (const 1)
def draws := (count ⊞ const 1) ⊡ const 2
def mask := seed ⊞ reg 11 ⊞ draws
def dst := mask ⊞ reg 11 ⊞ reg 11
def tmp := seed ⊞ (const 5 ⊡ reg 11 ⊞ draws)
def out := tmp ⊞ const 1
def start := out ⊞ const 3 ⊡ reg 11

def entry : List Expr :=
  [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 10]

def setup : List Expr :=
  [reg 11,reg 8,load (hdr ⊞ const 2),const 1,reg 5,reg 6,labels,seed,
    rank ⊞ const 1,rank' ⊞ const 1,mask,dst,
    load (hdr ⊞ const 1),load (hdr ⊞ const 1),seed ⊞ reg 11,mask]

def solve : List Expr :=
  [reg 11,load work,load (work ⊞ const 1),load hdr,load rank,load rank',reg 8,
    left,left ⊞ reg 11,mask,rank ⊞ const 1 ⊞ reg 11,
    right,right ⊞ reg 11,mask ⊞ reg 11,rank' ⊞ const 1 ⊞ reg 11,
    dst,dst ⊞ reg 11,start,load (hdr ⊞ const 1),seed ⊞ reg 11,count,tmp,reg 10,
    costs,costs ⊞ reg 11,out]

def call := setup ++ solve

def finish : List Expr :=
  [reg 0,reg 11,reg 10,reg 1,reg 2,reg 5,reg 6,keep,out,reg 7,tmp]

theorem entry_size : argsSize entry = 11 := rfl
theorem call_size : argsSize call ≤ 2500 := by decide
theorem finish_size : argsSize finish ≤ 500 := by decide

end Arg

structure Regs (m c N b A : ℕ) (x : Addr) (st : State) : Prop where
  edges : st.regs 0 = m
  src : st.regs 1 = x.s
  dst : st.regs 2 = x.t
  sign : st.regs 5 = x.sg
  mag : st.regs 6 = x.sz
  base : st.regs 7 = x.base
  size : st.regs 8 = N
  bound : st.regs 10 = A
  count : st.regs 11 = c

variable {m n r N b A W : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {x : Addr} {st : State}

def finalArgs (m c N b A : ℕ) (x : Addr) :=
  [m,c,A,x.s,x.t,x.sg,x.sz,x.work m+2,(x.call m c N b A).out,x.base,(x.call m c N b A).tmp]

noncomputable def sampleArgs (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (x : Addr) (N b A : ℕ) :=
  let S := live G H
  PriceLink.sampleArgs (G := graph G S) (H := graph H S)
    (x.trial m S.card N b A) (x.call m S.card N b A) N b A

end GraphicMI.Ram.Raw
