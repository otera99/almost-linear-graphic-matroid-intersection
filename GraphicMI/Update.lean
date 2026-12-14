module

public import GraphicMI.Recovery
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace GraphicMI

variable {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- Expand the expected weight of a set using its membership probabilities. -/
theorem score_eq_sum (μ : Ω → ℝ) (u : E → ℤ) (S : Ω → Finset E) :
    score μ u S = ∑ e, mean μ (fun ω => if e ∈ S ω then 1 else 0) * (u e : ℝ) := by
  have expand (ω : Ω) :
      ∑ e ∈ S ω, u e = ∑ e : E, (if e ∈ S ω then (1 : ℤ) else 0) * u e := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext e
    simp
  simp only [score, mean, expand, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Unconditional drift for each label implies the weighted update inequality
for every nonnegative integer objective. -/
theorem update_of_coordinatewise {μ : Ω → ℝ} {α : ℝ} {t : ℕ}
    {T F : ℕ → Ω → Finset E}
    (h : ∀ s ≤ t, ∀ e : E,
      (1 - α) * mean μ (fun ω => if e ∈ T s ω then 1 else 0) +
        α * mean μ (fun ω => if e ∈ F s ω then 1 else 0) ≤
        mean μ (fun ω => if e ∈ T (s + 1) ω then 1 else 0)) :
    Update μ α t T F := by
  intro u hu s hs
  simp only [score_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simpa only [add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (h s hs e) (Int.cast_nonneg (hu e) : (0 : ℝ) ≤ (u e : ℝ))

end GraphicMI
