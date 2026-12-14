module

public import GraphicMI.SavedArboricity

/-!
# The certified circulation solver as the informed packing oracle

A zero budget returns the empty packing. For a single forest the starting
spanning forest is maximum. Larger budgets use the solver's recursive
packing attempts on the original loopless label type.
-/

@[expose] public section

namespace GraphicMI.ScaledSolver

open LGraph

set_option synthInstance.maxSize 2048

universe v e

abbrev ArborTape (E : Type e) (N b : ℕ) :=
  (i : Fin N) → PackingTape E (i.val + 1) N (b + 1) 1

variable {V : Type v} {E : Type e} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {N b : ℕ} (F : ScaledSolver.{max v e}) (G : LGraph V E) (hg : G.Loopless)
  (hn : Fintype.card (E ⊕ E) ≤ N)

noncomputable def arborQuery (τ : ArborTape E N b) : (j : ℕ) → Option (G.Packed j)
  | 0 => some ⟨∅, Blocks.empty G 0⟩
  | 1 => some ⟨G.start, Blocks.leaf G.start_spanning.1⟩
  | i + 2 => if hi : i + 2 ≤ N then
      F.packTrial G hg hn (by omega) hi (fun _ => 1) (b+1) 1 (τ ⟨i+1, hi⟩)
    else none

theorem arborQuery_max (τ : ArborTape E N b) {j : ℕ} {B : G.Packed j}
    (h : F.arborQuery G hg hn τ j = some B) : G.MaximumPacking j B.labels := by
  refine ⟨B.blocks.packing, ?_⟩
  intro I hi
  match j with
  | 0 =>
    rw [packing_zero_iff.mp hi]
    exact Nat.zero_le _
  | 1 =>
    rw [arborQuery] at h
    obtain rfl := Option.some.inj h
    change I.card ≤ G.start.card
    have hle := G.rank_mono (Finset.subset_univ I)
    rwa [G.rank_forest (packing_one_iff.mp hi), rank_eq_of_spanningForest G.start_spanning] at hle
  | i + 2 =>
    rw [arborQuery] at h
    split at h
    next hi' =>
      have p := F.pack_guarantee G hg hn (by omega) hi' (Nat.succ_pos b) le_rfl
        (a := fun _ => 1) (A := 1) (by simp)
      have ho := p.correct (fun _ => τ ⟨i+1, hi'⟩) 1 B h
      simpa using ho I hi
    next => contradiction

noncomputable def arborQuery_rank (τ : ArborTape E N b) {j : ℕ} {B : G.Packed j}
    (h : F.arborQuery G hg hn τ j = some B) : G.SavedRank j B.labels.card := by
  by_cases hsmall : j ≤ 1
  · exact smallRank hsmall (F.arborQuery_max G hg hn τ h)
  by_cases hh : B.labels.card < Fintype.card E
  · match j with
    | 0 | 1 => omega
    | i + 2 =>
      rw [arborQuery] at h
      split at h
      next hi => exact F.packTrialRank G hg hn (by omega) hi (τ ⟨i+1, hi⟩) h hh
      next => contradiction
  · exact G.fullRank j (Nat.le_of_not_lt hh)

theorem arborQuery_risk (b : ℕ) :
    Risk (N ^ (b+1)) N (fun τ : ArborTape E N b => ¬∀ j, j ≤ N → F.arborQuery G hg hn τ j ≠ none) := by
  classical
  let T := fun i : Fin N => PackingTape E (i.val + 1) N (b+1) 1
  let bad := fun i : Fin N => fun τ : ArborTape E N b =>
    F.arborQuery G hg hn τ (i.val+1) = none
  have hb (i : Fin N) : Risk (N ^ (b+1)) 1 (bad i) := by
    obtain ⟨j, hj⟩ := i
    cases j with
    | zero => exact Risk.never (by simp [bad, arborQuery])
    | succ j =>
      have hj' : j + 2 ≤ N := hj
      let a := F.packTrial G hg hn (by omega) hj' (fun _ => 1) (b+1) 1
      have hr : Risk (N ^ (b+1)) 1 (fun t => a t = none) := by
        have hc := (F.pack_guarantee G hg hn (by omega) hj' (Nat.succ_pos b)
          (A := 1) le_rfl (a := fun _ => 1) (by simp)).counts 1
        rw [Restart.failed_prefixes, Fintype.card_fun, Fintype.card_fin,
          pow_one, pow_one, pow_one] at hc
        rw [Risk.iff_count, one_mul]
        exact hc
      have hp := Risk.project (Equiv.piSplitAt (⟨j+1, hj⟩ : Fin N) T) hr
      unfold bad
      simp only [arborQuery, dite_eq_left hj']
      exact hp
  have hr := Risk.any hb
  rw [Fintype.card_fin] at hr
  apply hr.mono
  intro τ h
  push Not at h
  obtain ⟨j, hj, hfail⟩ := h
  cases j with
  | zero => simp [arborQuery] at hfail
  | succ j => exact ⟨⟨j, hj⟩, hfail⟩

noncomputable def informed (b : ℕ) : G.Informed (ArborTape E N b) N b where
  query := F.arborQuery G hg hn
  maximum := fun τ _ _ h => F.arborQuery_max G hg hn τ h
  rank := fun τ _ _ h => F.arborQuery_rank G hg hn τ h
  risk := F.arborQuery_risk G hg hn b

/-- Theorem 2 using the actual solver calls, with the lower rank certificate
extracted from the final circulation and the accepted child partitions. -/
theorem saved_arbor_guarantee (hN : 2 ≤ N) (hb : 0 < b) :
    Restart.Guarantee ((F.informed G hg hn b).attempt hg) SavedArborOutput.Valid (N ^ b) :=
  (F.informed G hg hn b).guarantee hg (by rw [Fintype.card_sum] at hn; omega) hN hb

end GraphicMI.ScaledSolver
