module

public import GraphicMI.Ram.StepSpec

/-! Execute any prefix of a pair trial. The two masks are updated
in place. No intermediate flow has to be retained by the loop. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots FlowDriver Reduction Project LGraph

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  (X : Source G N) (Y : Source H N) (C : CostBuffer m)
  (k l : ℕ) (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m))

noncomputable def loopPairSpec (w d j u : ℕ) : Spec Unit where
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
      (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,r,levels N,(selected G m).card,(selected H m).card,k,l,N,
      s1,j1,f1,root1,s2,j2,f2,root2,C.s,C.t,0,0,base,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,0] ∧ ret ≤ frontier N d (j+3*u)⌝ *
    Assn.list s1 (EntryScan.names G.src) *
    Assn.list j1 (EntryScan.names G.dst) *
    Assn.list s2 (EntryScan.names H.src) *
    Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits (T u)).toList *
    Assn.list f2 (CentroidRoots.bits (U u)).toList *
    Assn.list root1 (column n X.roots) *
    Assn.list root2 (column r Y.roots) *
    C.mem *
    (tmp ↦ 0) *
    Assn.list seed draws *
    Assn.free ret (2^w-ret)

variable {w d j u c D R W f go : ℕ} {Q p : Program} (t : Fin R → ℕ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4200 in
theorem loop_pair (hp : p.procs[f]? = some (loop go))
    (L : Limits N m n r D d j W w u) (hu : u ≤ R)
    (h : ∀ i : Fin R, pairStep X Y C k l draws div T U p Q go w c D i.val (t i)) :
    Meets w p f ((loopPairSpec X Y C k l draws div T U w d j u).withCost
      fun _ _ => spent t u + 20) := by
  have hz : spent t 0 = 0 := by simp [spent]
  sep_enter v with hbase
  sep_for (fun pos (x : ℕ) =>
    ⟨[m,n,r,levels N,(selected G m).card,(selected H m).card,k,l,N,
      s1,j1,f1,root1,s2,j2,f2,root2,C.s,C.t,0,0,x,classBudget N,
      Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,u,div,tmp,0,pos],
      x ≤ frontier N d (j+3*pos),
      (spent t u : ℤ) - spent t pos - 10*((u : ℤ)-pos)+6,
      [Assn.list s1 (EntryScan.names G.src),
    Assn.list j1 (EntryScan.names G.dst),
    Assn.list s2 (EntryScan.names H.src),
    Assn.list j2 (EntryScan.names H.dst),
    Assn.list f1 (CentroidRoots.bits (T pos)).toList,
    Assn.list f2 (CentroidRoots.bits (U pos)).toList,
    Assn.list root1 (column n X.roots),
    Assn.list root2 (column r Y.roots),
    C.mem,
    (tmp ↦ 0),
    Assn.list seed draws,
    Assn.free x (2^w-x)]⟩) with x
  · have hi := lt_of_lt_of_le hhi hu
    obtain ⟨ht,hq,xs,B,hgo⟩ := h ⟨pos,hi⟩
    have ho := rank_eq X ht
    have ho' := rank_eq Y hq
    obtain ⟨hc,hs,hx⟩ := L.step B hhi hinv
    unfold stop at hx
    unfold start at hs hx
    have ht' := spent_step t hi
    sep_step from ()
    sep_run
  · sep_run

end GraphicMI.Ram.ForestRound
