module

public import GraphicMI.Ram.LoopSplit
public import GraphicMI.Ram.LoopLimits

/-! Preserve the precise last pair flow and its two gate counts. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots FlowDriver Reduction Project LGraph

wram_def trialRun (preP go : ℕ)
    (m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,count,div,tmp,flag) {
  x := preP(m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,count,div,tmp,flag)
  endPos := go(m,n,r,H,o,h,k,l,N,s1,j1,f1,root1,s2,j2,f2,root2,s,t,j,z,x,K,r1,J,r2,A,seed,count,div,tmp,flag)
  info := x+(3*n+3*r+16*m+15*(H*n)+15*(H*r))
  mem[tmp] := info
  return endPos
}

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  (X : Source G N) (Y : Source H N) (C : CostBuffer m)
  (k l : ℕ) (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m))

noncomputable def runPairSpec (g q : ℕ) (xs : List ℕ) (w d j u : ℕ) : Spec Unit where
  pre _ args := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ) (s2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,k,l,N,
      s1,j1,f1,root1,s2,j2,f2,root2,C.s,C.t,0,0,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,0] ∧ base ≤ frontier N d j⌝ *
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
    Assn.free base (2^w-base)
  post _ args ret := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ) (s2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (info : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,k,l,N,
      s1,j1,f1,root1,s2,j2,f2,root2,C.s,C.t,0,0,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,0] ∧ ret ≤ frontier N d (j+3*(u+1)) ∧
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
    Assn.free ret (2^w-ret)

variable {w d j u c D W f preP go t time : ℕ} {Q p : Program} {xs : List ℕ}

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4600 in
theorem run_pair (ht : G.SpanningForest (T u)) (hq : H.SpanningForest (U u))
    (hp : p.procs[f]? = some (trialRun preP go))
    (L : Limits N m n r D d j W w (u+1))
    (hpre : Meets w p preP ((loopPairSpec X Y C k l draws div T U w d j u).withCost
      fun _ _ => t+20))
    (B : Bill Q c D N m time (pairData (X.stage ht) (Y.stage hq) C k l 0 0) xs)
    (hgo : Meets w p go ((tickPairSpec X Y ht hq C k l draws u div (T (u+1)) (U (u+1))
      w c xs).withCost fun _ _ => charge n r m N time + 200)) :
    Meets w p f ((runPairSpec X Y C k l draws div T U (X.stage ht).g (Y.stage hq).g
      xs w d j u).withCost fun _ _ => t+time) := by
  have ho := rank_eq X ht
  have ho' := rank_eq Y hq
  have hl := B.length.le.trans (pair_fits _ _ C L.left L.right B.valid).arcs
  sep_enter v with hbase
  sep_step from () with hx
  obtain ⟨hc,hs,hx'⟩ := L.step B (Nat.lt_succ_self u) hx
  have hh : start n r m N x < 2^w :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hs)
  have he := layout n r m N x
  unfold stop at hx'
  unfold start at hs hx' hh
  have ha : 512 < 2^w := by unfold finish pad at hh; omega
  have hg : next n r m N x+2+pad m N+pad m N+pad m N+xs.length < 2^w := by
    unfold finish at hh
    omega
  have hn : levels N * n = cells n N := rfl
  have hr : levels N * r = cells r N := rfl
  sep_step from ()
  sep_run

end GraphicMI.Ram.ForestRound
