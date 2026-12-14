module

public import GraphicMI.Restart

/-!
# Clearing a polynomial workspace after blocks of failed trials

A fresh run pays for a clear only after each complete block of k
rejections. The charge is assigned to the next trial. With a clearing
budget of (N+2)^D, the fixed block length 2D+1 bounds the entire
expected clearing overhead by one, including all repeated clears.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GraphicMI.Restart

variable {Ω β : Type*} (attempt : Ω → Option β)

/-- Charge C at rejections k, 2k, 3k, ... if they are reached. -/
noncomputable def clearCost (k : ℕ) (C : ℝ≥0∞) (τ : ℕ → Ω) : ℝ≥0∞ :=
  ∑' i : ℕ, (pending attempt (k * (i + 1))).indicator (fun _ => C) τ

noncomputable def blockCost (k : ℕ) (C : ℝ≥0∞) (cost : Ω → ℝ≥0∞) (τ : ℕ → Ω) : ℝ≥0∞ :=
  total attempt cost τ + clearCost attempt k C τ

variable {k n : ℕ} {τ : ℕ → Ω}

/-- Exactly floor(n/k) clears if the first successful trial has index n. -/
theorem clearCost_eq (hk : 0 < k) (C : ℝ≥0∞) (hn : τ ∈ pending attempt n)
    (hs : attempt (τ n) ≠ none) :
    clearCost attempt k C τ = ((n / k : ℕ) : ℝ≥0∞) * C := by
  have he (i : ℕ) : τ ∈ pending attempt (k * (i + 1)) ↔ i ∈ Finset.range (n / k) := by
    rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    constructor
    · intro h
      exact Nat.le_of_not_lt fun hlt => hs ((run_none attempt τ _).mp h n hlt)
    · intro h
      exact (run_none attempt τ _).mpr fun j hj =>
        (run_none attempt τ _).mp hn j (hj.trans_le h)
  rw [clearCost, tsum_eq_sum (s := Finset.range (n / k))]
  · trans ∑ _i ∈ Finset.range (n / k), C
    · exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem ((he i).mpr hi) _
    · simp
  · intro i hi
    exact Set.indicator_of_notMem (mt (he i).mp hi) _

/-- On each terminating execution the series equals the finite trial
sum up to first success, plus exactly the charged workspace clears. -/
theorem blockCost_eq (hk : 0 < k) (C : ℝ≥0∞) (cost : Ω → ℝ≥0∞)
    (hn : τ ∈ pending attempt n) (hs : attempt (τ n) ≠ none) :
    blockCost attempt k C cost τ =
      (∑ i ∈ Finset.range (n + 1), cost (τ i)) + ((n / k : ℕ) : ℝ≥0∞) * C := by
  rw [blockCost, clearCost_eq attempt hk C hn hs, total, tsum_eq_sum (s := Finset.range (n + 1))]
  · refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => Set.indicator_of_mem ?_ _)
    exact (run_none attempt τ i).mpr fun j hj => (run_none attempt τ n).mp hn j
      (hj.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · intro i hi
    refine Set.indicator_of_notMem (fun hp => hs ((run_none attempt τ i).mp hp n ?_)) _
    exact Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)

theorem clearCost_zero (k : ℕ) (C : ℝ≥0∞) (h : τ ∉ pending attempt k) :
    clearCost attempt k C τ = 0 := by
  unfold clearCost
  trans ∑' _i : ℕ, (0 : ℝ≥0∞)
  · refine tsum_congr fun i => Set.indicator_of_notMem (fun hp => h ?_) _
    exact (run_none attempt τ _).mpr fun j hj =>
      (run_none attempt τ _).mp hp j (hj.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)))
  · simp

theorem blockCost_first_success (hk : 0 < k) (C : ℝ≥0∞) (cost : Ω → ℝ≥0∞)
    (hs : attempt (τ 0) ≠ none) :
    blockCost attempt k C cost τ = cost (τ 0) := by
  rw [blockCost, total_first_success attempt cost τ hs,
    clearCost_zero attempt k C (fun h => hs ((run_none attempt τ k).mp h 0 hk)), add_zero]

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem measurable_clearCost (k : ℕ) (C : ℝ≥0∞) :
    Measurable (clearCost attempt k C) :=
  Measurable.tsum fun _ => measurable_const.indicator
    (measurableSet_pending attempt (Set.toFinite _).measurableSet _)

namespace Guarantee

variable {attempt} {valid : β → Prop} {M N D b : ℕ}

theorem clearTail (h : Guarantee attempt valid M) (k : ℕ) (C : ℝ≥0∞) :
    iid (uniform Ω) {τ | 0 < clearCost attempt k C τ} ≤ (M : ℝ≥0∞)⁻¹ ^ k := by
  refine (measure_mono ?_).trans (h.probability k)
  intro τ hτ
  by_contra hp
  exact (ne_of_gt hτ) (clearCost_zero attempt k C hp)

theorem expectedClear (h : Guarantee attempt valid M) (hM : 2 ≤ M) (hk : 0 < k)
    {C : ℝ≥0∞} (hC : 2 * C ≤ (M : ℝ≥0∞) ^ k) :
    (∫⁻ τ, clearCost attempt k C τ ∂iid (uniform Ω)) ≤ 1 := by
  let q := (M : ℝ≥0∞)⁻¹ ^ k
  have hq : q ≤ 2⁻¹ := by
    rw [show q = ((M : ℝ≥0∞) ^ k)⁻¹ from ENNReal.inv_pow.symm, ENNReal.inv_le_inv]
    exact_mod_cast hM.trans (Nat.le_pow hk)
  have hcq : C * q ≤ 2⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, show C * q * 2 = 2 * C * q by ac_rfl]
    exact (mul_le_mul_left hC q).trans (by
      rw [show q = ((M : ℝ≥0∞) ^ k)⁻¹ from ENNReal.inv_pow.symm]
      exact ENNReal.mul_inv_le_one _)
  unfold clearCost
  rw [lintegral_tsum]
  · refine (tsum_le_tsum (g := fun i : ℕ => (2 : ℝ≥0∞)⁻¹ ^ i * 2⁻¹) ?_).trans ?_
    · intro i
      dsimp only
      rw [lintegral_indicator_const (measurableSet_pending attempt (Set.toFinite _).measurableSet _)]
      refine (mul_le_mul_right (h.probability _) C).trans ?_
      rw [pow_mul, pow_succ]
      change C * (q ^ i * q) ≤ _
      rw [show C * (q ^ i * q) = q ^ i * (C * q) by ac_rfl]
      exact mul_le_mul' (pow_le_pow_left₀ bot_le hq i) hcq
    · rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
      exact ENNReal.mul_inv_le_one _
  · intro i
    exact (measurable_const.indicator (measurableSet_pending attempt
      (Set.toFinite _).measurableSet _)).aemeasurable

theorem expectedBlockCost (h : Guarantee attempt valid M) (hM : 2 ≤ M) (hk : 0 < k)
    {C : ℝ≥0∞} (hC : 2 * C ≤ (M : ℝ≥0∞) ^ k) (cost : Ω → ℝ≥0∞) :
    (∫⁻ τ, blockCost attempt k C cost τ ∂iid (uniform Ω)) ≤
      2 * (∫⁻ x, cost x ∂uniform Ω) + 1 := by
  unfold blockCost
  rw [lintegral_add_right _ (measurable_clearCost attempt k C)]
  exact add_le_add (h.expectedCost cost) (h.expectedClear hM hk hC)

theorem blockCostTail (h : Guarantee attempt valid M) (hk : 0 < k)
    (C : ℝ≥0∞) (cost : Ω → ℝ≥0∞) (T : ℝ≥0∞) :
    iid (uniform Ω) {τ | T < blockCost attempt k C cost τ} ≤
      (M : ℝ≥0∞)⁻¹ + uniform Ω {x | T < cost x} := by
  let E := {x | attempt x = none} ∪ {x | T < cost x}
  have he : MeasurableSet E := (Set.toFinite _).measurableSet
  have hsub : {τ | T < blockCost attempt k C cost τ} ⊆ (fun τ : ℕ → Ω => τ 0) ⁻¹' E := by
    intro τ ht
    by_cases hf : attempt (τ 0) = none
    · exact Or.inl hf
    · exact Or.inr (show T < cost (τ 0) by rwa [← blockCost_first_success attempt hk C cost hf])
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_pi_apply 0) he, iid, Measure.infinitePi_map_eval]
  refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
  have hp := h.probability 1
  rwa [tail attempt (Set.toFinite _).measurableSet, pow_one, pow_one] at hp

/-- A fixed block length depending only on the workspace degree. -/
theorem clearBudget (hN : 2 ≤ N) (hb : 0 < b) {C : ℝ≥0∞}
    (hC : C ≤ ((N : ℝ≥0∞) + 2)^D) :
    2 * C ≤ ((N ^ b : ℕ) : ℝ≥0∞) ^ (2 * D + 1) := by
  refine (mul_le_mul_right hC 2).trans ?_
  have hsq : N + 2 ≤ N ^ 2 := by
    have h := Nat.mul_le_mul_right N hN
    rw [pow_two]
    omega
  have h : 2 * (N + 2) ^ D ≤ (N ^ b) ^ (2 * D + 1) := by
    refine (Nat.mul_le_mul hN (Nat.pow_le_pow_left hsq D)).trans ?_
    rw [← pow_mul, Nat.mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_left (Nat.le_pow hb) _
  exact_mod_cast h

/-- Variable trial costs are allowed to depend on acceptance. -/
theorem polynomialClear (h : Guarantee attempt valid (N ^ b)) (hN : 2 ≤ N) (hb : 0 < b)
    {C : ℝ≥0∞} (hC : C ≤ ((N : ℝ≥0∞) + 2)^D) (cost : Ω → ℝ≥0∞) (T : ℝ≥0∞) :
    (∫⁻ τ, blockCost attempt (2 * D + 1) C cost τ ∂iid (uniform Ω)) ≤
      2 * (∫⁻ x, cost x ∂uniform Ω) + 1 ∧
    iid (uniform Ω) {τ | T < blockCost attempt (2 * D + 1) C cost τ} ≤
      ((N ^ b : ℕ) : ℝ≥0∞)⁻¹ + uniform Ω {x | T < cost x} :=
  ⟨h.expectedBlockCost (hN.trans (Nat.le_pow hb)) (Nat.succ_pos _)
    (clearBudget hN hb hC) cost, h.blockCostTail (Nat.succ_pos _) C cost T⟩

/-- A worst-case single trial bound gives exactly the original tail at T. -/
theorem polynomialClear_bounded (h : Guarantee attempt valid (N ^ b)) (hN : 2 ≤ N) (hb : 0 < b)
    {C : ℝ≥0∞} (hC : C ≤ ((N : ℝ≥0∞) + 2)^D) {cost : Ω → ℝ≥0∞} {T : ℝ≥0∞}
    (ht : ∀ x, cost x ≤ T) :
    (∫⁻ τ, blockCost attempt (2 * D + 1) C cost τ ∂iid (uniform Ω)) ≤ 2 * T + 1 ∧
    iid (uniform Ω) {τ | T < blockCost attempt (2 * D + 1) C cost τ} ≤
      ((N ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨he, hp⟩ := h.polynomialClear hN hb hC cost T
  have hm : (∫⁻ x, cost x ∂uniform Ω) ≤ T := by
    simpa using lintegral_mono (μ := uniform Ω) (g := fun _ => T) ht
  refine ⟨he.trans (add_le_add_left (mul_le_mul_right hm 2) _), ?_⟩
  have hz : {x | T < cost x} = ∅ := Set.eq_empty_of_forall_notMem (fun x => (ht x).not_gt)
  simpa only [hz, measure_empty, add_zero] using hp

end Guarantee
end GraphicMI.Restart
