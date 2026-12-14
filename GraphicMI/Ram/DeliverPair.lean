module

public import GraphicMI.Ram.RunPair
public import GraphicMI.Ram.ChildFinal

/-! Read both children from the last flow, preserving each source
column and the parent's last result. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots Project LGraph

wram_def deliver (runP childP : ℕ)
    (m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,count,div,tmp,flag,labels,out) {
  endPos := runP(m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,count,div,tmp,flag)
  info := mem[tmp]
  d := (m+H*m+1)*512
  dst := info+2+d+d+d
  y := childP(m,o,h,flag,info,dst,s1,j1,s2,j2,labels,out)
  return endPos
}

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  (X : Source G N) (Y : Source H N) (C : CostBuffer m)
  (k l : ℕ) (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m))

noncomputable def deliverPairSpec (id : Fin m → ℕ) (A : Finset (Fin m)) (g q : ℕ) (xs : List ℕ) (w d j u : ℕ) : Spec Unit where
  pre _ args := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ) (s2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (labels : ℕ) (out : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,k,l,N,
      s1,j1,f1,root1,s2,j2,f2,root2,C.s,C.t,0,0,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,0,labels,out] ∧ base ≤ frontier N d j ∧
      out+Child.bothSpace m < 2^w⌝ *
    Assn.list s1 (EntryScan.names G.src) *
    Assn.list j1 (EntryScan.names G.dst) *
    Assn.list s2 (EntryScan.names H.src) *
    Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits (T 0)).toList *
    Assn.list f2 (CentroidRoots.bits (U 0)).toList *
    Assn.list root1 (column n X.roots) *
    Assn.list root2 (column r Y.roots) *
    C.mem *
    (tmp ↦ 0) *
    Assn.list seed draws *
    Assn.list labels (Child.data id) * Assn.free out (Child.bothSpace m) * Assn.free base (2^w-base)
  post _ args ret := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ) (s2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (labels : ℕ) (out : ℕ) (info : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,k,l,N,
      s1,j1,f1,root1,s2,j2,f2,root2,C.s,C.t,0,0,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,0,labels,out] ∧ ret ≤ frontier N d (j+3*(u+1)) ∧
      info+2+pad m N+pad m N+pad m N+xs.length < 2^w ∧ 512 < 2^w⌝ *
    Assn.list s1 (EntryScan.names G.src) *
    Assn.list j1 (EntryScan.names G.dst) *
    Assn.list s2 (EntryScan.names H.src) *
    Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits (T (u+1))).toList *
    Assn.list f2 (CentroidRoots.bits (U (u+1))).toList *
    Assn.list root1 (column n X.roots) *
    Assn.list root2 (column r Y.roots) *
    C.mem *
    (tmp ↦ info) * (info ↦ g) * (info+1 ↦ q) *
    Assn.list (info+2+pad m N+pad m N+pad m N) xs *
    Assn.list seed draws *
    Assn.list labels (Child.data id) * Child.both G H A A id out * Assn.free ret (2^w-ret)

variable {w d j u f runP childP t g q : ℕ} {p : Program} {xs : List ℕ}

set_option maxHeartbeats 3900000 in
set_option maxRecDepth 4600 in
theorem deliver_pair (id : Fin m → ℕ) (A : Finset (Fin m))
    (hp : p.procs[f]? = some (deliver runP childP))
    (hrun : Meets w p runP ((runPairSpec X Y C k l draws div T U g q xs w d j u).withCost
      fun _ _ => t))
    (hchild : Meets w p childP ((Child.pairSpec G H A id xs (selected G m).card g
      (selected H m).card q w).withCost fun _ _ => Child.bothTime m A.card A.card)) :
    Meets w p f ((deliverPairSpec X Y C k l draws div T U id A g q xs w d j u).withCost
      fun _ _ => t+Child.bothTime m A.card A.card+200) := by
  sep_enter v with hb hout
  sep_step from ()
  have hs := pad.eq_def m N
  iterate 3 sep_step
  subst_vars
  have hl : EntryScan.names G.src = srcCells G := rfl
  have hl' : EntryScan.names G.dst = dstCells G := rfl
  have hr : EntryScan.names H.src = srcCells H := rfl
  have hr' : EntryScan.names H.dst = dstCells H := rfl
  sep_apply congrArg (Assn.list s1) hl
  sep_apply congrArg (Assn.list j1) hl'
  sep_apply congrArg (Assn.list s2) hr
  sep_apply congrArg (Assn.list j2) hr'
  sep_step from ()
  sep_apply congrArg (Assn.list s1) hl.symm
  sep_apply congrArg (Assn.list j1) hl'.symm
  sep_apply congrArg (Assn.list s2) hr.symm
  sep_apply congrArg (Assn.list j2) hr'.symm
  sep_run

end GraphicMI.Ram.ForestRound
