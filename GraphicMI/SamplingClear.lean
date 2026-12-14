module

public import GraphicMI.SamplingTrial
public import GraphicMI.ClearCost

/-!
# Tail and expectation of an adaptive trial with periodic workspace clearing

The number of clears on a terminating path is exactly the number of
complete blocks of failures. One extra unit of confidence exponent is
enough to cover all rejection-sampling delays.
-/

@[expose] public section

namespace GraphicMI.Sampling

open MeasureTheory WordRAM
open scoped ENNReal

variable {β : Type*} {c : Cost} {valid : β → Prop} {n N b k D M : ℕ}

namespace Attempt

variable (A : Attempt β)

noncomputable def clear (k : ℕ) (C : ℝ≥0∞) (ω : Bits) : ℝ≥0∞ :=
  ∑' i : ℕ, (A.pending (k * (i+1))).indicator (fun _ => C) ω

noncomputable def block (k : ℕ) (C : ℝ≥0∞) (c : Cost) (ω : Bits) : ℝ≥0∞ :=
  A.total c ω + A.clear k C ω

theorem block_eq {ω : Bits} {j : ℕ} (hj : ω ∈ A.pending j)
    (hs : (A.rest^[j]) ω ∉ A.failed) (hk : 0 < k) (C : ℝ≥0∞) (c : Cost) :
    A.block k C c ω =
      (∑ i ∈ Finset.range (j+1), c ((A.rest^[i]) ω)) + (↑(j/k) : ℝ≥0∞) * C := by
  have he (i) : ω ∈ A.pending i ↔ i ≤ j :=
    ⟨fun h => Nat.le_of_not_lt fun hlt => hs (h j hlt),fun h u hu => hj u (hu.trans_le h)⟩
  have hclear (i) : ω ∈ A.pending (k*(i+1)) ↔ i ∈ Finset.range (j/k) := by
    rw [he,Finset.mem_range,← Nat.succ_le_iff,Nat.le_div_iff_mul_le hk,Nat.mul_comm]
  apply congrArg₂ (· + ·)
  · rw [total,tsum_eq_sum (s := Finset.range (j+1))]
    · exact Finset.sum_congr rfl fun i hi =>
        Set.indicator_of_mem ((he i).mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _
    · exact fun i hi => Set.indicator_of_notMem (fun hm =>
        hi (Finset.mem_range.mpr (Nat.lt_succ_of_le ((he i).mp hm)))) _
  · rw [clear,tsum_eq_sum (s := Finset.range (j/k))]
    · trans ∑ _i ∈ Finset.range (j/k), C
      · exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem ((hclear i).mpr hi) _
      · simp
    · exact fun i hi => Set.indicator_of_notMem (mt (hclear i).mp hi) _

theorem measurable_clear (k : ℕ) (C : ℝ≥0∞) : Measurable (A.clear k C) :=
  Measurable.tsum fun _ => measurable_const.indicator (A.measurable_pending _)

theorem expected_clear (hk : 0 < k) (hM : 2 ≤ M)
    (hp : coins A.failed ≤ (M:ℝ≥0∞)⁻¹) {C : ℝ≥0∞} (hc : 2*C ≤ (M:ℝ≥0∞)^k) :
    (∫⁻ ω, A.clear k C ω ∂coins) ≤ 1 := by
  have hq : coins A.failed ^ k ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ bot_le hp k).trans ?_
    rw [← ENNReal.inv_pow,ENNReal.inv_le_inv]
    exact_mod_cast hM.trans (Nat.le_pow hk)
  have hcq : C * coins A.failed ^ k ≤ 2⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le,mul_right_comm,mul_comm C]
    exact (mul_le_mul' hc (pow_le_pow_left₀ bot_le hp k)).trans
      (by rw [← ENNReal.inv_pow]; exact ENNReal.mul_inv_le_one _)
  unfold clear
  rw [lintegral_tsum]
  · refine (tsum_le_tsum (g := fun i : ℕ => (2:ℝ≥0∞)⁻¹ ^ i * 2⁻¹) ?_).trans ?_
    · intro i
      dsimp only
      rw [lintegral_indicator_const (A.measurable_pending _),A.tail,pow_mul,pow_succ,
        ← mul_assoc,mul_comm C,mul_assoc]
      exact mul_le_mul' (pow_le_pow_left₀ bot_le hq i) hcq
    · rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
      exact ENNReal.mul_inv_le_one _
  · exact fun _ => (measurable_const.indicator (A.measurable_pending _)).aemeasurable

theorem block_tail (hk : 0 < k) (C t : ℝ≥0∞) (c : Cost) :
    coins {ω | t < A.block k C c ω} ≤ coins A.failed + coins {ω | t < c ω} := by
  refine (measure_mono ?_).trans (measure_union_le A.failed {ω | t < c ω})
  intro ω hw
  by_cases h : ω ∈ A.failed
  · exact .inl h
  · have eq := A.block_eq (j := 0) (ω := ω) (by simp [pending]) h hk C c
    simp only [Nat.zero_add,Finset.sum_range_one,Function.iterate_zero_apply,Nat.zero_div,
      Nat.cast_zero,zero_mul,add_zero] at eq
    exact .inr (show t < c ω by rwa [← eq])

end Attempt

variable {A : Attempt β}

theorem Estimate.with_clear (h : Estimate A valid c n (N^b)) (hN : 2 ≤ N) (hb : 0 < b)
    {C : ℝ≥0∞} (hC : C ≤ ((N:ℝ≥0∞)+2)^D) (T : ℝ≥0∞) :
    let total := A.block (2*D+1) C (fun ω => T + c ω)
    (∫⁻ ω, total ω ∂coins) ≤ 2*(T+50*n)+1 ∧
    ∀ d : ℕ, coins {ω | T + (12*(d:ℝ≥0∞)+26)*n < total ω} ≤
      ((N^b:ℕ):ℝ≥0∞)⁻¹ + (n:ℝ≥0∞)*2⁻¹ ^ d := by
  dsimp only [Attempt.block]
  rw [lintegral_add_right _ (A.measurable_clear _ _)]
  refine ⟨add_le_add (h.restart T).2.2.1
    (A.expected_clear (Nat.succ_pos _) h.positive h.reject (Restart.Guarantee.clearBudget hN hb hC)),
    fun d => ?_⟩
  refine (A.block_tail (Nat.succ_pos _) C _ (fun ω => T+c ω)).trans
    (add_le_add h.reject ((measure_mono ?_).trans (h.work.tail d)))
  intro ω hw
  exact lt_of_not_ge fun hle => not_le_of_gt hw (add_le_add (le_refl T) hle)

def cutoff (n N b : ℕ) := Nat.clog 2 (n * N^(b+1))

theorem cutoff_risk (n b : ℕ) (hN : 2 ≤ N) :
    ((N^(b+1):ℕ):ℝ≥0∞)⁻¹ + (n:ℝ≥0∞)*2⁻¹ ^ cutoff n N b ≤ ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  have h : (n:ℝ≥0∞)*2⁻¹ ^ cutoff n N b ≤ ((N^(b+1):ℕ):ℝ≥0∞)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le,mul_right_comm,← ENNReal.inv_pow]
    have hh : (n:ℝ≥0∞)*((N^(b+1):ℕ):ℝ≥0∞) ≤ 2 ^ cutoff n N b := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n*N^(b+1))
    exact (mul_le_mul_left hh _).trans (ENNReal.mul_inv_le_one _)
  refine (add_le_add (le_refl _) h).trans ?_
  rw [← two_mul,Nat.cast_pow,Nat.cast_pow]
  refine (mul_le_mul_left (show (2:ℝ≥0∞) ≤ N by exact_mod_cast hN) _).trans_eq ?_
  rw [ENNReal.inv_pow, pow_succ', ENNReal.mul_inv_cancel_left
    (by exact_mod_cast (show N ≠ 0 by omega)) (ENNReal.natCast_ne_top _), ENNReal.inv_pow]

/-- One more unit of confidence absorbs both adaptive draws and retries,
including all workspace clearing. -/
theorem Estimate.high_probability (h : Estimate A valid c n (N^(b+1))) (hN : 2 ≤ N)
    {C : ℝ≥0∞} (hC : C ≤ ((N:ℝ≥0∞)+2)^D) (T : ℝ≥0∞) :
    let total := A.block (2*D+1) C (fun ω => T + c ω)
    (∫⁻ ω, total ω ∂coins) ≤ 2*(T+50*n)+1 ∧
    coins {ω | T + (12*(cutoff n N b : ℝ≥0∞)+26)*n < total ω} ≤ ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  have hs := h.with_clear hN (Nat.succ_pos _) hC T
  exact ⟨hs.1,(hs.2 _).trans (cutoff_risk n b hN)⟩

end GraphicMI.Sampling
