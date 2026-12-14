module

public import GraphicMI.ScaledNetworks
import Mathlib.Tactic.NormNum

/-!
# The scaled solver on the actual adaptive trajectories

The same schedule supplies the correctness, probability and call bounds.
The exponent j permits an additional polylogarithmic multiplier. For
the split problem this result is for one SPLIT invocation, not the
disjoint-union batching of all subproblems at a depth of Algorithm 3.
-/

@[expose] public section

namespace GraphicMI.ScaledSolver

open Filter Topology

universe v w e

section Split

variable (F : ScaledSolver.{max v e})

/-- Uniform word sizes and total solver cost for a full invocation of
Algorithm 2. This covers all possible tapes, including failed ones. -/
theorem split_calls (b d : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type v} {E : Type e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LGraph V E) (hG : G.Loopless) (hN : Fintype.card (E ⊕ E) ≤ N)
        {k l : ℕ} (hk : 0 < k) (hl : 0 < l), k ≤ N → l ≤ N →
        ∀ (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A,
          (G.splitSchedule hG hN hk hl).TrialCalls F D j δ (Sum.elim a a) τ := by
  obtain ⟨D, bound⟩ := calls.{max v e,v,v,e,e} F (15 * 48) (by norm_num) b d
  refine ⟨D, ?_⟩
  intro j δ hδ
  filter_upwards [bound j δ hδ, eventually_ge_atTop 2] with N h hn
  intro A hA V E _ _ _ _ G hG hN k l hk hl hu hv a ha τ
  exact h A hA _ _ (G.splitSchedule_small hG hN hk hl hn hu hv hA (Sum.elim a a)
    (by rintro (i | i) <;> exact ha i) b) τ

variable {V : Type v} {E : Type e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {k l N b A : ℕ} (G : LGraph V E) (hG : G.Loopless)
  (hN : Fintype.card (E ⊕ E) ≤ N) (hk : 0 < k) (hl : 0 < l)

noncomputable def splitRun (a : E → ℤ) (b A : ℕ)
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :=
  ScaledPlan.run ((G.splitSchedule hG hN hk hl).plan F) (Sum.elim a a) b A τ

theorem split_correct (a : E → ℤ) (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :
    let Z := F.splitRun G hG hN hk hl a b A τ
    Disjoint Z.toLeft Z.toRight ∧
      ∀ I, G.Packing (k + l) I → (∑ e ∈ I, a e) ≤ ∑ e ∈ Z.toLeft ∪ Z.toRight, a e := by
  let plan := (G.splitSchedule hG hN hk hl).plan F
  have hd := ScaledPlan.valid plan (Sum.elim a a) τ
  refine ⟨hd, ?_⟩
  intro I hI
  obtain ⟨J, hj, rfl⟩ := ScaledSplit.packing_iff_legal.mp hI
  have h := ScaledPlan.dominates plan (Sum.elim a a) hN τ J hj
  rw [ScaledSplit.profit a hj.1, ScaledSplit.profit a hd] at h
  exact h

theorem split_miss (a : E → ℤ) (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (∑ τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A,
      (miss (ScaledSplit.Legal G k l) (perturb (Sum.elim a a) N τ.1)
        (F.splitRun G hG hN hk hl a b A τ) : ℝ)) /
      (Fintype.card (ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) : ℝ) ≤
      1 / (N : ℝ) ^ b :=
  ScaledPlan.miss_bound ((G.splitSchedule hG hN hk hl).plan F) (Sum.elim a a)
    (scaledAlphabet_pos hk hl N) hN hn (by rintro (i | i) <;> exact hA i) b

end Split

section Pair

variable (F : ScaledSolver.{max v w e})

/-- Uniform word sizes and total solver cost in the optimization trial
of Corollary 4, after deleting labels that are loops on either side. -/
theorem pair_calls (b d : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type v} {W : Type w} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
        [DecidableEq V] [DecidableEq W] [DecidableEq E]
        (G : LGraph V E) (H : LGraph W E) (hN : Fintype.card E ≤ N)
        {k l : ℕ} (hk : 0 < k) (hl : 0 < l), k ≤ N → l ≤ N →
        ∀ (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ τ : ScaledInput (G.Live H) (scaledAlphabet k l N) N b A,
          ((G.restrict (G.embed H)).pairSchedule (H.restrict (G.embed H))
            (G.left_loopless H) (G.right_loopless H) ((G.live_card H).trans hN) hk hl).TrialCalls
              F D j δ (G.liveProfit H a) τ := by
  obtain ⟨D, bound⟩ := calls.{max v w e,v,w,e,e} F (13 * 48) (by norm_num) b d
  refine ⟨D, ?_⟩
  intro j δ hδ
  filter_upwards [bound j δ hδ, eventually_ge_atTop 2] with N h hn
  intro A hA V W E _ _ _ _ _ _ G H hN k l hk hl hu hv a ha τ
  exact h A hA _ _ ((G.restrict (G.embed H)).pairSchedule_small (H.restrict (G.embed H))
    (G.left_loopless H) (G.right_loopless H) ((G.live_card H).trans hN) hk hl hn hu hv hA
    (G.liveProfit H a) (fun i => ha i.val) b) τ

variable {V : Type v} {W : Type w} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E] {k l N b A : ℕ}
  (G : LGraph V E) (H : LGraph W E) (hN : Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l)

noncomputable def pairAttempt (a : E → ℤ) (b A : ℕ) :
    ScaledInput (G.Live H) (scaledAlphabet k l N) N b A → Option (Finset E) :=
  let Q := (G.restrict (G.embed H)).pairSchedule (H.restrict (G.embed H))
    (G.left_loopless H) (G.right_loopless H) ((G.live_card H).trans hN) hk hl
  G.restore H (ScaledPlan.attempt (Q.plan F) (G.liveProfit H a) b A)

theorem pair_guarantee [NeZero k] [NeZero l] {a : E → ℤ}
    (hsize : 2 ≤ N) (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (F.pairAttempt G H hN hk hl a b A)
      (G.CommonPackingOptimum H k l a) (N ^ b) := by
  unfold pairAttempt
  apply G.restore_packing_guarantee H
  apply Restart.guarantee _ _ (hsize.trans (Nat.le_pow hb))
  · intro τ I hi
    obtain ⟨⟨h₁, h₂⟩, hopt⟩ := ScaledPlan.exact _ _ ((G.live_card H).trans hN) τ hi
    exact ⟨h₁, h₂, hopt⟩
  · exact ScaledPlan.rejections _ _ ((G.live_card H).trans hN) (by omega)
      (G.liveProfit_le H hA) b

end Pair
end GraphicMI.ScaledSolver
