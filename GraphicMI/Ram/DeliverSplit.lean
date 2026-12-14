module

public import GraphicMI.Ram.DeliverPair
public import GraphicMI.Ram.RunSplit

/-! Read both children from the last flow, preserving each source
column and the parent's last result. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots Project LGraph

variable {m n N : ℕ} {G : LGraph (Fin n) (Fin m)}
  (X : Source G N) (C E : CostBuffer m)
  (k l : ℕ) (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m))

noncomputable def deliverSplitSpec (id : Fin m → ℕ) (A B : Finset (Fin m)) (g q : ℕ) (xs : List ℕ) (w d j u : ℕ) : Spec Unit where
  pre _ args := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,n,n,levels N,(selected G m).card,(selected G m).card,k,l,N,
      s1,j1,f1,roots,s1,j1,f2,roots,C.s,C.t,E.s,E.t,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,1,labels,out] ∧ base ≤ frontier N d j ∧
      out+Child.bothSpace m < 2^w⌝ *
    Assn.list s1 (EntryScan.names G.src) *
    Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits (T 0)).toList *
    Assn.list f2 (CentroidRoots.bits (U 0)).toList *
    Assn.list roots (column n X.roots) *
    C.mem *
    E.mem *
    (tmp ↦ 0) *
    Assn.list seed draws *
    Assn.list labels (Child.data id) * Assn.free out (Child.bothSpace m) * Assn.free base (2^w-base)
  post _ args ret := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (labels : ℕ) (out : ℕ) (info : ℕ),
    ⌜args = [m,n,n,levels N,(selected G m).card,(selected G m).card,k,l,N,
      s1,j1,f1,roots,s1,j1,f2,roots,C.s,C.t,E.s,E.t,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,1,labels,out] ∧ ret ≤ frontier N d (j+3*(u+1)) ∧
      info+2+pad m N+pad m N+pad m N+xs.length < 2^w ∧ 512 < 2^w⌝ *
    Assn.list s1 (EntryScan.names G.src) *
    Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits (T (u+1))).toList *
    Assn.list f2 (CentroidRoots.bits (U (u+1))).toList *
    Assn.list roots (column n X.roots) *
    C.mem *
    E.mem *
    (tmp ↦ info) * (info ↦ g) * (info+1 ↦ q) *
    Assn.list (info+2+pad m N+pad m N+pad m N) xs *
    Assn.list seed draws *
    Assn.list labels (Child.data id) * Child.both G G A B id out * Assn.free ret (2^w-ret)

variable {w d j u f runP childP t g q : ℕ} {p : Program} {xs : List ℕ}

set_option maxHeartbeats 3900000 in
set_option maxRecDepth 4600 in
theorem deliver_split (id : Fin m → ℕ) (A B : Finset (Fin m))
    (hp : p.procs[f]? = some (deliver runP childP))
    (hrun : Meets w p runP ((runSplitSpec X C E k l draws div T U g q xs w d j u).withCost
      fun _ _ => t))
    (hchild : Meets w p childP ((Child.splitSpec G A B id xs (selected G m).card g
      (selected G m).card q w).withCost fun _ _ => Child.bothTime m A.card B.card)) :
    Meets w p f ((deliverSplitSpec X C E k l draws div T U id A B g q xs w d j u).withCost
      fun _ _ => t+Child.bothTime m A.card B.card+200) := by
  sep_enter v with hb hout
  sep_step from ()
  have hs := pad.eq_def m N
  iterate 3 sep_step
  subst_vars
  have hl : EntryScan.names G.src = srcCells G := rfl
  have hl' : EntryScan.names G.dst = dstCells G := rfl
  sep_apply congrArg (Assn.list s1) hl
  sep_apply congrArg (Assn.list j1) hl'
  sep_step from ()
  sep_apply congrArg (Assn.list s1) hl.symm
  sep_apply congrArg (Assn.list j1) hl'.symm
  sep_run

end GraphicMI.Ram.ForestRound
