module

public import MinCostFlow.Statement.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace GraphicMI

open Filter Topology

/-- Every fixed polylogarithmic factor fits into an arbitrarily small
positive power of the number of edge labels, for all sufficiently large inputs. -/
theorem polylog_le_rpow (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, C * Real.log ((m : ℝ) + 2) ^ k ≤ ((m : ℝ) + 2) ^ δ := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).const_mul_left C).bound one_pos
  filter_upwards [ht.eventually h] with m hm
  have hn : 0 ≤ ((m : ℝ) + 2) ^ δ := Real.rpow_nonneg (by positivity) _
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg hn] at hm
  exact (le_abs_self _).trans hm

end GraphicMI
