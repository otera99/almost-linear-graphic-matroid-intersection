module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace GraphicMI

/-- Bound the expected error of the final candidate in a trial of `t + 1` rounds.
The two expected state scores `U₁` and `U₂` move toward the candidate scores
`V₁` and `V₂`. Their combined deficit from `A` pays for each round's error. -/
theorem lastCandidate (U₁ U₂ V₁ V₂ error : ℕ → ℝ) (A α : ℝ) (t : ℕ)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hupper : ∀ s ≤ t + 1, U₁ s + U₂ s ≤ A)
    (hinit : 0 ≤ U₁ 0 + U₂ 0)
    (herr : ∀ s ≤ t, 0 ≤ error s)
    (hscore : ∀ s ≤ t, A + error s ≤ V₁ s + V₂ s)
    (hstep₁ : ∀ s ≤ t, (1 - α) * U₁ s + α * V₁ s ≤ U₁ (s + 1))
    (hstep₂ : ∀ s ≤ t, (1 - α) * U₂ s + α * V₂ s ≤ U₂ (s + 1)) :
    α * error t ≤ (1 - α) ^ (t + 1) * A := by
  have hq : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have step (s : ℕ) (hs : s ≤ t) :
      A - (U₁ (s + 1) + U₂ (s + 1)) + α * error s ≤
        (1 - α) * (A - (U₁ s + U₂ s)) := by
    linarith only [hstep₁ s hs, hstep₂ s hs, mul_le_mul_of_nonneg_left (hscore s hs) hα.le]
  have decay (s : ℕ) (hs : s ≤ t) :
      A - (U₁ s + U₂ s) ≤ (1 - α) ^ s * A := by
    induction s with
    | zero =>
      rw [pow_zero, one_mul]
      exact sub_le_self _ hinit
    | succ s ih =>
      have hs' : s ≤ t := Nat.le_of_succ_le hs
      rw [pow_succ', mul_assoc]
      exact (le_add_of_nonneg_right (mul_nonneg hα.le (herr s hs'))).trans
        ((step s hs').trans (mul_le_mul_of_nonneg_left (ih hs') hq))
  rw [pow_succ', mul_assoc]
  exact (le_add_of_nonneg_left (sub_nonneg.mpr (hupper (t + 1) le_rfl))).trans
    ((step t le_rfl).trans (mul_le_mul_of_nonneg_left (decay t le_rfl) hq))

end GraphicMI
