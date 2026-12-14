module

public import MinCostFlow.Statement.Main

/-! A bound uniform in the size of each flow instance. -/

public section

namespace GraphicMI

open Filter Topology

/-- For any fixed exponent slack, one constant covers every network size,
including the finitely many sizes for which the slack may be exceeded. -/
theorem uniform_exponent (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ,
      ((k : ℝ) + 2) ^ (1 + ε k) ≤ C * ((k : ℝ) + 2) ^ (1 + δ) := by
  let ratio (k : ℕ) := ((k : ℝ) + 2) ^ (1 + ε k) / ((k : ℝ) + 2) ^ (1 + δ)
  have base (k : ℕ) : 1 ≤ (k : ℝ) + 2 :=
    one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have denom (k : ℕ) : 0 < ((k : ℝ) + 2) ^ (1 + δ) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (base k)) _
  have bounded : IsBoundedUnder (· ≤ ·) atTop ratio := by
    refine ⟨1, eventually_map.mpr ?_⟩
    exact (hε.eventually_le_const hδ).mono fun k hk =>
      (div_le_one (denom k)).mpr
        (Real.rpow_le_rpow_of_exponent_le (base k) (add_le_add_right hk 1))
  obtain ⟨C, hC⟩ := bounded.bddAbove_range
  refine ⟨max 1 C, le_max_left _ _, fun k => (div_le_iff₀ (denom k)).mp ?_⟩
  exact (hC (Set.mem_range_self k)).trans (le_max_right _ _)

end GraphicMI
