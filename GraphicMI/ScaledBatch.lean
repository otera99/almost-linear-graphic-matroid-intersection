module

public import GraphicMI.ScaledAlgorithm
public import GraphicMI.FlowBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform batch bounds for the horizon at step size 1/(2K). -/

public section

namespace GraphicMI

open Filter Topology MinCostFlow WordRAM

theorem scaledRounds_le {N : ℕ} (hN : 0 < N) (b A : ℕ) :
    scaledRounds N b A ≤ 4 * trialRounds N b A := by
  let x := 2 * N ^ (b + 1) * profitBudget N (perturbRange N b) A
  let K := classBudget N
  have hk : 0 < K := classBudget_pos _
  have hx : 1 < x * K := by
    have h := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hN (n := b + 1))
      (profitBudget_pos N (perturbRange N b) A)) hk
    unfold x
    rw [mul_assoc 2, mul_assoc 2]
    omega
  have hh : Nat.clog 2 (x * (2 * K)) ≤ Nat.clog 2 (x * K) + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ', mul_left_comm x]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hp := Nat.clog_pos (by decide : 1 < 2) hx
  change (2 * K) * Nat.clog 2 (x * (2 * K)) ≤ _
  calc
    _ ≤ (2 * K) * (2 * Nat.clog 2 (x * K)) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * (K * Nat.clog 2 (x * K)) := by ring

theorem scaledRounds_eventually (b d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      (scaledRounds N b A : ℝ) ≤ Real.log ((N : ℝ) + 2) ^ 4 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, trialRounds_eventually b d,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 4)] with N hn hT hL
  intro A ha
  let L := Real.log ((N : ℝ) + 2)
  change 4 ≤ L at hL
  calc
    _ ≤ 4 * (trialRounds N b A : ℝ) := by exact_mod_cast scaledRounds_le hn b A
    _ ≤ L * L ^ 3 := mul_le_mul hL (hT A ha) (Nat.cast_nonneg _) (by linarith)
    _ = L ^ 4 := by ring

/-- Reserve all scaled rounds, and optionally an extra fixed power of the
logarithm, within a single almost-linear bound on encoded solver calls. -/
theorem scaled_calls_eventually (c : ℕ) (K : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (B : ℝ) (hB : 1 ≤ B) (b d : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ I : Instance, I.IsValid → Fits N B (b + d + 8 + 1) I →
      ∀ t : ℕ, (t : ℝ) ≤ timeBound K ε I →
        wordSize c I.encode ≤ D * (Nat.log 2 (N + 2) + 1) ∧
        (scaledRounds N b A : ℝ) * (Real.log ((N : ℝ) + 2) ^ j * t) ≤
          ((N : ℝ) + 2) ^ (1 + δ) := by
  let q := b + d + 8 + 1
  refine ⟨c * (2 * (q + 2) + 16), ?_⟩
  intro j δ hδ
  filter_upwards [flow_time K ε hε B hB q (4 + j) hδ,
    parameters_of_fits B q, scaledRounds_eventually b d] with N ht hs hr
  intro A hA I hv hf t h
  obtain ⟨hn,he,hu,hc⟩ := hs I hf
  refine ⟨word_bound c N (q + 2) I.encode (encoding_bound I hv _ hn he hu hc), ?_⟩
  apply le_trans _ (ht I hf)
  rw [pow_add, mul_assoc]
  have hp : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  exact mul_le_mul (hr A hA) (mul_le_mul_of_nonneg_left h (pow_nonneg hp _))
    (by positivity) (by positivity)

end GraphicMI
