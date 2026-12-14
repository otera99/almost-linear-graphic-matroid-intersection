module

public import GraphicMI.Ram.RunPair

/-! Preserve the precise last split flow and its two gate counts. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots FlowDriver Reduction Project LGraph

variable {m n N : ℕ} {G : LGraph (Fin n) (Fin m)}
  (X : Source G N) (C E : CostBuffer m)
  (k l : ℕ) (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m))

noncomputable def runSplitSpec (g q : ℕ) (xs : List ℕ) (w d j u : ℕ) : Spec Unit where
  pre _ args := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,n,levels N,(selected G m).card,(selected G m).card,k,l,N,
      s1,j1,f1,roots,s1,j1,f2,roots,C.s,C.t,E.s,E.t,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,1] ∧ base ≤ frontier N d j⌝ *
    Assn.list s1 (EntryScan.names G.src) *
    Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits (T 0)).toList *
    Assn.list f2 (CentroidRoots.bits (U 0)).toList *
    Assn.list roots (column n X.roots) *
    C.mem *
    E.mem *
    (tmp ↦ 0) *
    Assn.list seed draws *
    Assn.free base (2^w-base)
  post _ args ret := ⨆ (s1 : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ)
      (base : ℕ) (seed : ℕ) (tmp : ℕ) (info : ℕ),
    ⌜args = [m,n,n,levels N,(selected G m).card,(selected G m).card,k,l,N,
      s1,j1,f1,roots,s1,j1,f2,roots,C.s,C.t,E.s,E.t,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,1] ∧ ret ≤ frontier N d (j+3*(u+1)) ∧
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
    Assn.free ret (2^w-ret)

variable {w d j u c D W f preP go t time : ℕ} {Q p : Program} {xs : List ℕ}

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4600 in
theorem run_split (ht : G.SpanningForest (T u)) (hq : G.SpanningForest (U u))
    (hp : p.procs[f]? = some (trialRun preP go))
    (L : Limits N m n n D d j W w (u+1))
    (hpre : Meets w p preP ((loopSplitSpec X C E k l draws div T U w d j u).withCost
      fun _ _ => t+20))
    (B : Bill Q c D N m time (splitData (X.stage ht) (X.stage hq) C E k l 0 0) xs)
    (hgo : Meets w p go ((tickSplitSpec X ht hq C E k l draws u div (T (u+1)) (U (u+1))
      w c xs).withCost fun _ _ => charge n n m N time + 200)) :
    Meets w p f ((runSplitSpec X C E k l draws div T U (X.stage ht).g (X.stage hq).g
      xs w d j u).withCost fun _ _ => t+time) := by
  have ho := rank_eq X ht
  have ho' := rank_eq X hq
  have hl := B.length.le.trans (split_fits _ _ C E L.left B.valid).arcs
  sep_enter v with hbase
  sep_step from () with hx
  obtain ⟨hc,hs,hx'⟩ := L.step B (Nat.lt_succ_self u) hx
  have hh : start n n m N x < 2^w :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hs)
  have he := layout n n m N x
  unfold stop at hx'
  unfold start at hs hx' hh
  have ha : 512 < 2^w := by unfold finish pad at hh; omega
  have hg : next n n m N x+2+pad m N+pad m N+pad m N+xs.length < 2^w := by
    unfold finish at hh
    omega
  have hn : levels N * n = cells n N := rfl
  sep_step from ()
  sep_run

end GraphicMI.Ram.ForestRound
