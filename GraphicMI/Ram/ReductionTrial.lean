module

public import GraphicMI.Ram.ReductionRound

/-! Total times for assembly, solution and readback of the precise
instances visited by the three trial policies, even after bad draws. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open LGraph WordRAM CentroidRoots FlowDriver

set_option synthInstance.maxSize 8192

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {c D j b d A k l : ℕ} {δ : ℝ} {Q : Program}
    (X : Source G N) (Y : Source H N)
    (h : Allowance Q c D N b d j δ) (hA : A ≤ N^d)
    (a : Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)

include h hA ha

theorem ordinary_trial (τ : AlgorithmTape (Fin m) N b A) :
    let w := perturb a N τ.1
    let step := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) w
    let start := (selected G m,selected H m)
    Transcript N m (trialRounds N b A) j δ fun i t =>
      let U := trialLeft step start i.val τ.2
      let V := trialRight step start i.val τ.2
      ∃ (hu : G.SpanningForest U) (hv : H.SpanningForest V),
        PairRun Q c D 1 1 (X.stage hu) (Y.stage hv) w t := by
  intro w step start
  refine transcript ?_
  intro i
  obtain ⟨hu,hv⟩ : G.SpanningForest (trialLeft step start i.val τ.2) ∧
      H.SpanningForest (trialRight step start i.val τ.2) :=
    (Policy.spec (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) X.size w).invariant
      (init := start) ⟨selected_spanning G,selected_spanning H⟩ i.val τ.2
  have hn : 1 ≤ N := by have := h.1; omega
  obtain ⟨t,ht,hs⟩ := pair_round h X.size hn hn hA (le_max_left _ _) (X.stage hu) (Y.stage hv) a ha τ.1
  exact ⟨t,⟨hu,hv,ht⟩,hs⟩

variable (hk : 0 < k) (hl : 0 < l) (hu : k ≤ N) (hv : l ≤ N)
include hu hv

theorem pair_trial (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) :
    let w := perturb a N τ.1
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl w
    Transcript N m (scaledRounds N b A) j δ fun i t =>
      let s := P.state τ.2 i.val
      PairRun Q c D k l (X.stage s.1.property) (Y.stage s.2.property) w t := by
  intro w P
  refine transcript ?_
  intro i
  let s := P.state τ.2 i.val
  exact pair_round h X.size hu hv hA (le_max_right _ _)
    (X.stage s.1.property) (Y.stage s.2.property) a ha τ.1

theorem split_trial (hN : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let w := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hN w
    Transcript N m (scaledRounds N b A) j δ fun i t =>
      let s := P.state τ.2 i.val
      SplitRun Q c D k l s (X.stage s.1.property) (X.stage s.2.property) w t := by
  intro w P
  refine transcript ?_
  intro i
  let s := P.state τ.2 i.val
  exact split_round h X.size hu hv hA (le_max_right _ _) s
    (X.stage s.1.property) (X.stage s.2.property) (Sum.elim a a)
    (by rintro (e | e) <;> exact ha e) τ.1

end GraphicMI.Ram.Reduction
