module

public import GraphicMI.Ram.PricePublish
public import GraphicMI.Ram.LoopPair

/-! Run the first R−1 ordinary rounds and the special last round on the
same heap, copying the certificate to a caller-specified buffer only on
acceptance. The input masks hold the two initial spanning forests. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep WordRAM.Std CentroidRoots
open ForestRound (loopPairSpec rank_eq)

wram_def trial (runP lastP copyP : ℕ)
    (m,n,r,H,o,h,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,base,K,seed,count,tmp,B,a,b,out) {
  last := runP(m,n,r,H,o,h,1,1,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,0,0,base,K,0,1,0,1,seed,count,0,tmp,0)
  endPos := lastP(m,n,r,H,o,h,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,last,B,a,b)
  v := copyP(n,r,m,H,last,tmp,out)
  return endPos
}

variable {n r m N W d j count : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N) (C : CostBuffer m) (a : Fin m → ℤ) (z : ℕ × ℕ)
    (B : ℕ) (draws : List ℕ)

noncomputable def trialSpec (count : ℕ) (result : Option (Certified (Fin m))) (W d j : ℕ) :
    Spec Unit where
  pre _ args :=
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ) (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (out : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,N,i,j1,f1,root1,
      i2,j2,f2,root2,C.s,C.t,base,classBudget N,seed,count,tmp,B,z.1,z.2,out] ∧
      base ≤ frontier N d j⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits (selected G m)).toList *
    Assn.list f2 (CentroidRoots.bits (selected H m)).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (negCosts a z).mem * (tmp ↦ 0) * Assn.list seed draws *
    Assn.free out (3*m) * Assn.free base (2^W-base)
  post _ args v :=
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ) (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (out : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,N,i,j1,f1,root1,
      i2,j2,f2,root2,C.s,C.t,base,classBudget N,seed,count,tmp,B,z.1,z.2,out] ∧
      v ≤ frontier N d (j+3*count+6)⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (negCosts a z).mem * (tmp ↦ status result) * Assn.list seed draws *
    Assn.list out (buffer B result) * Assn.free v (2^W-v)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem trial_meets {p : Program} {f runP lastP copyP t s : ℕ}
    (T U : ℕ → Finset (Fin m))
    (ht : G.SpanningForest (T count)) (hu : H.SpanningForest (U count))
    (cert : Certified (Fin m)) (hG : T 0 = selected G m) (hH : U 0 = selected H m)
    (hw : 1 < 2^W) (hp : p.procs[f]? = some (trial runP lastP copyP))
    (hrun : Meets W p runP ((loopPairSpec X Y C 1 1 draws 0 T U W d j count).withCost
      fun _ _ => t))
    (hlast : Meets W p lastP ((attemptSpec X Y ht hu C a z B cert W d (j+3*count)).withCost
      fun _ _ => s))
    (hcopy : Meets W p copyP ((publishSpec G H B cert N W).withCost
      fun _ _ => publishCost m)) :
    Meets W p f ((trialSpec X Y C a z B draws count (guarded G H cert) W d j).withCost
      fun _ _ => t+s+publishCost m+220) := by
  have ho := rank_eq X ht
  have hh := rank_eq Y hu
  have hk : Nat.clog 2 1 = 0 := by decide
  sep_enter u with hb
  rw [← hG,← hH]
  sep_step from ()
  sep_step from ()
  have he : (last ↦ SplitCheck.bit (G.Forest cert.forest ∧ H.Forest cert.forest)) =
      (last ↦ accept G H cert) := rfl
  sep_apply he
  sep_step from ()
  sep_run

end GraphicMI.Ram.PriceLink
