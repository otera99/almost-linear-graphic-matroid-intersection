module

public import GraphicMI.NetworkSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for adaptive batches of flow calls. -/

@[expose] public section
namespace GraphicMI

open Filter Topology MinCostFlow WordRAM

theorem trialRounds_eventually (b d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      (trialRounds N b A : ℝ) ≤ Real.log ((N : ℝ) + 2) ^ 3 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let C : ℝ := 12 * (2 * (b : ℝ) + d + 15)
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (C * 16))] with N hn hL
  intro A hA
  let L := Real.log ((N : ℝ) + 2)
  change C * 16 ≤ L at hL
  have h := (Nat.cast_le (α := ℝ)).mpr (trialRounds_bound (by omega : 0 < N) hA b)
  push_cast at h
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ C * ((Nat.log 2 N : ℝ) + 1) ^ 2 := h
    _ ≤ C * (4 * L) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (log_control hn) _) hC
    _ = (C * 16) * L ^ 2 := by ring
    _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    _ = L ^ 3 := by ring

/-- A per-call word and time bound, normalized by the entire number of rounds. -/
def CallBound (c N R D : ℕ) (δ : ℝ) (I : Instance) (t : ℕ) : Prop :=
  wordSize c I.encode ≤ D * (Nat.log 2 (N + 2) + 1) ∧
    (R : ℝ) * t ≤ ((N : ℝ) + 2) ^ (1 + δ)

theorem calls_eventually (c : ℕ) (K : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (b d : ℕ) :
    ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ I : Instance, I.IsValid → Fits N (13 * 48) (b + d + 8 + 1) I →
      ∀ t : ℕ, (t : ℝ) ≤ timeBound K ε I → CallBound c N (trialRounds N b A) D δ I t := by
  let j := b + d + 8 + 1
  refine ⟨c * (2 * (j + 2) + 16), ?_⟩
  intro δ hδ
  filter_upwards [flow_time K ε hε (13 * 48) (by norm_num) j 3 hδ,
    parameters_of_fits (13 * 48) j, trialRounds_eventually b d] with N ht hs hr
  intro A hA I hv hf t h
  obtain ⟨hn,he,hu,hc⟩ := hs I hf
  refine ⟨word_bound c N (j + 2) I.encode (encoding_bound I hv _ hn he hu hc), ?_⟩
  apply le_trans _ (ht I hf)
  exact mul_le_mul (hr A hA) h (Nat.cast_nonneg _)
    (le_trans (Nat.cast_nonneg _) (hr A hA))

theorem sum_calls {R : ℕ} (t : Fin R → ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, (R : ℝ) * t i ≤ B) :
    (∑ i, (t i : ℝ)) ≤ B := by
  by_cases he : R = 0
  · subst R
    simpa using hb
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  simp [nsmul_eq_mul]

end GraphicMI
