module

public import GraphicMI.Ram.ForestRoundSpec

/-! Prepare both compact hierarchies before running the pair round. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction Project

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
  (ht : G.SpanningForest T) (hu : H.SpanningForest U) (C : CostBuffer m) (k l : ℕ)

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem pair_meets {p : Program} {w f hier go c t t₁ t₂ a b : ℕ} {xs : List ℕ}
    {S P : Finset (Fin m)}
    (hp : p.procs[f]? = some (pair hier go))
    (h1 : Meets w p hier ((HierarchyRAM.spec X ht w).withCost fun _ _ => t₁))
    (h2 : Meets w p hier ((HierarchyRAM.spec Y hu w).withCost fun _ _ => t₂))
    (hgo : Meets w p go ((allocPairSpec (X.stage ht) (Y.stage hu) C k l a b S P w c xs).withCost
      fun _ _ => t)) :
    Meets w p f ((pairSpec X Y ht hu C k l a b S P w c xs).withCost fun _ _ =>
      t + t₁ + t₂ + 200) := by
  have hold := fun _ : True => h2
  clear h2
  sep_enter u with hpos
  have hf : finish (next n r m N base) (pad m N) < 2^w :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hpos)
  have hh : next n r m N base < 2^w := by unfold finish at hf; omega
  have hw : 12 < 2^w := by unfold finish pad at hf; omega
  have hx : base+cells n N+cells n N+cells n N+HierarchyRAM.space n m (cells n N) < 2^w :=
    by unfold next at hh; omega
  have hy : cut n m N base+cells r N+cells r N+cells r N+HierarchyRAM.space r m (cells r N) < 2^w :=
    by unfold next at hh; unfold cut; omega
  have he := next_eq n r m N base
  have he' := cut_eq n m N base
  have hc : levels N*n = cells n N := rfl
  have hd : levels N*r = cells r N := rfl
  have hsp := space hh
  rw [he,he'] at hsp
  rw [he'] at hy
  have hw' := hh
  rw [he] at hw'
  sep_apply hsp
  sep_apply (source X ht i j1 f1).symm
  sep_apply (source Y hu i2 j2 f2).symm
  iterate 10 sep_step
  subst_vars
  sep_step from ()
  clear h1
  have h2 := hold trivial
  sep_step from ()
  sep_apply source X ht i j1 f1
  sep_apply source Y hu i2 j2 f2
  rw [he] at hpos
  sep_step from ()
  sep_run

end GraphicMI.Ram.ForestRound
