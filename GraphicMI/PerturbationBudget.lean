module

public import GraphicMI.PerturbationTrial
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer parameters for a trial

The profit bound here is uniform over all perturbations, so the dimensions
of the random tape are known before the first perturbation is drawn.
-/

@[expose] public section

namespace GraphicMI

/-- Smallest power of two at least the right side of (10). -/
def perturbRange (N b : ℕ) := 2 ^ Nat.clog 2 (2 * N ^ (b + 1))

/-- Class count K in (15), with D as in (14). -/
def classBudget (N : ℕ) := 2 ^ Nat.clog 2 (2 * (1 + Nat.clog 2 (2 * N)))

/-- A common upper bound for the profit of any subset when a e ≤ A. -/
def profitBudget (N R A : ℕ) := N * ((N * R + 1) * A + R) + 1

/-- A sufficient integral number of rounds for (12) at step size 1/K.
The ceiling applies to the binary logarithm before multiplication by K. -/
def roundBudget (N b K U : ℕ) := K * Nat.clog 2 (2 * N ^ (b + 1) * U * K)

variable {N b K U R A : ℕ}

theorem perturbRange_lower (N b : ℕ) : 2 * N ^ (b + 1) ≤ perturbRange N b :=
  Nat.le_pow_clog (by decide) _

theorem classBudget_lower (N : ℕ) : 2 * (1 + Nat.clog 2 (2 * N)) ≤ classBudget N :=
  Nat.le_pow_clog (by decide) _

theorem classBudget_pos (N : ℕ) : 0 < classBudget N := Nat.pow_pos (by decide)

theorem profitBudget_pos (N R A : ℕ) : 0 < profitBudget N R A := Nat.succ_pos _

private theorem pow_clog_lt_twice {x : ℕ} (hx : 1 < x) :
    2 ^ Nat.clog 2 x < 2 * x := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hx
  calc
    _ = 2 * 2 ^ (Nat.clog 2 x - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self 2 hx) (by decide)

theorem perturbRange_upper (hN : 0 < N) (b : ℕ) :
    perturbRange N b < 4 * N ^ (b + 1) := by
  have h : 1 < 2 * N ^ (b + 1) := by
    have : 0 < N ^ (b + 1) := Nat.pow_pos hN
    omega
  simpa only [perturbRange, ← mul_assoc, show 2 * 2 = (4 : ℕ) by decide]
    using pow_clog_lt_twice h

theorem classBudget_upper (N : ℕ) : classBudget N ≤ 12 * (Nat.log 2 N + 1) := by
  have h := pow_clog_lt_twice (show 1 < 2 * (1 + Nat.clog 2 (2 * N)) by omega)
  have hl : Nat.clog 2 (2 * N) ≤ Nat.log 2 N + 1 + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  unfold classBudget
  omega

theorem profitBudget_bound {E : Type*} [Fintype E] (hN : Fintype.card E ≤ N)
    (a : E → ℤ) (hA : ∀ e, a e ≤ (A : ℤ)) (ξ : E → Fin R) (I : Finset E) :
    (∑ e ∈ I, perturb a N ξ e) ≤ (profitBudget N R A : ℤ) := by
  let M := (N * R + 1) * A + R
  have each (e : E) : perturb a N ξ e ≤ (M : ℤ) := by
    have hv : ((ξ e).val + 1 : ℤ) ≤ (R : ℤ) := by
      have := (ξ e).isLt
      omega
    unfold M perturb
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (hA e) (by positivity)) hv
  calc
    _ ≤ ∑ _e ∈ I, (M : ℤ) := Finset.sum_le_sum fun e _ => each e
    _ = ((I.card * M : ℕ) : ℤ) := by simp
    _ ≤ _ := Int.ofNat_le.mpr <| (Nat.mul_le_mul_right _ (I.card_le_univ.trans hN)).trans
      (Nat.le_succ _)

theorem roundBudget_pos (hN : 0 < N) (hK : 0 < K) (hU : 0 < U) (b : ℕ) :
    0 < roundBudget N b K U := by
  apply Nat.mul_pos hK
  apply Nat.clog_pos (by decide)
  have hp : 0 < N ^ (b + 1) * U * K := by positivity
  rw [mul_assoc 2, mul_assoc 2]
  omega

/-- The binary-logarithm count is sufficient for the natural-logarithm
hypothesis of `trial_of_recovery`. -/
theorem roundBudget_sufficient (hN : 0 < N) (hK : 0 < K) (hU : 0 < U) (b : ℕ) :
    Real.log (2 * (N : ℝ) ^ (b + 1) * U / (1 / (K : ℝ))) ≤
      1 / (K : ℝ) * ((roundBudget N b K U - 1 + 1 : ℕ) : ℝ) := by
  let x := 2 * N ^ (b + 1) * U * K
  have hx : 0 < x := by unfold x; positivity
  have hx' : (x : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 x := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) x
  have hlog : Real.log (x : ℝ) ≤ (Nat.clog 2 x : ℝ) := by
    have h := Real.log_le_log (by positivity) hx'
    rw [Real.log_pow] at h
    have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ht)
  rw [Nat.sub_add_cancel (roundBudget_pos hN hK hU b), one_div, div_inv_eq_mul]
  have hcast : 2 * (N : ℝ) ^ (b + 1) * U * K = (x : ℝ) := by
    unfold x
    simp
  rw [hcast, roundBudget, Nat.cast_mul K, ← mul_assoc, inv_mul_cancel₀
    (Nat.cast_pos.mpr hK : (0 : ℝ) < K).ne', one_mul]
  exact hlog

private theorem mul_pow_bound {x y B i j : ℕ} (hx : x ≤ B ^ i) (hy : y ≤ B ^ j) :
    x * y ≤ B ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem add_pow_bound {x y B i : ℕ} (hB : 2 ≤ B) (hx : x ≤ B ^ i) (hy : y ≤ B ^ i) :
    x + y ≤ B ^ (i + 1) := by
  rw [pow_succ']
  exact (Nat.add_le_add hx hy).trans ((two_mul _).symm.trans_le (Nat.mul_le_mul_right _ hB))

theorem profit_power {B d : ℕ} (hB : 2 ≤ B) (hn : N ≤ B) (hr : R ≤ B ^ (b + 3))
    (ha : A ≤ B ^ d) : profitBudget N R A ≤ B ^ (b + d + 8) := by
  have hn' : N ≤ B ^ 1 := by simpa using hn
  have hm := add_pow_bound hB (mul_pow_bound hn' hr)
    (show 1 ≤ B ^ (1 + (b + 3)) from Nat.pow_pos (by omega))
  have hs := add_pow_bound hB (mul_pow_bound hm ha)
    (hr.trans (Nat.pow_le_pow_right (by omega : 0 < B)
      (by omega : b + 3 ≤ 1 + (b + 3) + 1 + d)))
  have hx := add_pow_bound hB (mul_pow_bound hn' hs)
    (show 1 ≤ B ^ (1 + (1 + (b + 3) + 1 + d + 1)) from Nat.pow_pos (by omega))
  rw [show b + d + 8 = 1 + (1 + (b + 3) + 1 + d + 1) + 1 by omega]
  exact hx

/-- A convenient abbreviation for the trial length when the input weights
are bounded above by A. -/
def trialRounds (N b A : ℕ) : ℕ :=
  roundBudget N b (classBudget N) (profitBudget N (perturbRange N b) A)

theorem trialRounds_pos (hN : 0 < N) (b A : ℕ) : 0 < trialRounds N b A :=
  roundBudget_pos hN (classBudget_pos _) (profitBudget_pos _ _ _) _

/-- Explicit quadratic logarithmic bound, uniform in the sampled weights. -/
theorem trialRounds_bound {d : ℕ} (hN : 0 < N) (hA : A ≤ N ^ d) (b : ℕ) :
    trialRounds N b A ≤ 12 * (2 * b + d + 15) * (Nat.log 2 N + 1) ^ 2 := by
  let L := Nat.log 2 N + 1
  let B := 2 ^ L
  have hB : 2 ≤ B := by
    have h : 1 ≤ L := Nat.succ_pos _
    exact (show 2 = 2 ^ 1 by decide).trans_le (Nat.pow_le_pow_right (by decide) h)
  have hn : N ≤ B := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have ha : A ≤ B ^ d := hA.trans (Nat.pow_le_pow_left hn _)
  have hr : perturbRange N b ≤ B ^ (b + 3) := by
    rw [show b + 3 = 2 + (b + 1) by omega]
    exact (perturbRange_upper hN b).le.trans (mul_pow_bound
      (show 4 ≤ B ^ 2 from Nat.pow_le_pow_left hB 2) (Nat.pow_le_pow_left hn _))
  have hu := profit_power hB hn hr ha
  have hk : classBudget N ≤ B ^ 5 := by
    have hL : L ≤ B := Nat.lt_two_pow_self.le
    have h16 : 12 ≤ B ^ 4 := (by decide : 12 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB _)
    rw [show 5 = 4 + 1 by decide, pow_add, pow_one]
    exact (classBudget_upper N).trans (Nat.mul_le_mul h16 hL)
  let U := profitBudget N (perturbRange N b) A
  have harg : 2 * N ^ (b + 1) * U * classBudget N ≤ B ^ (2 * b + d + 15) := by
    have h2 : 2 ≤ B ^ 1 := by simpa using hB
    rw [show 2 * b + d + 15 = (1 + (b + 1) + (b + d + 8)) + 5 by omega]
    exact mul_pow_bound (mul_pow_bound (mul_pow_bound h2 (Nat.pow_le_pow_left hn _)) hu) hk
  have hlog : Nat.clog 2 (2 * N ^ (b + 1) * U * classBudget N) ≤
      L * (2 * b + d + 15) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact harg
  calc
    _ ≤ 12 * L * (L * (2 * b + d + 15)) := Nat.mul_le_mul (classBudget_upper N) hlog
    _ = 12 * (2 * b + d + 15) * L ^ 2 := by ring

end GraphicMI
