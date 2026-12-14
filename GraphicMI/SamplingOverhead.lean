module

public import GraphicMI.SamplingClear
public import GraphicMI.SplitCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb all sampling and confidence overhead in an arbitrary positive exponent. -/

@[expose] public section

namespace GraphicMI.Sampling

open Filter Topology
open scoped ENNReal

/-- Common bound on bounded-integer requests and array setups in all four trials. -/
def envelope (N R : ℕ) := (R+3) * ((Nat.clog 2 N + 3)^2 * (N+2))

/-- The additional exponent in the probability bound is fixed at one. -/
def Allowance (N b n : ℕ) (δ : ℝ) : Prop :=
  let X := (N:ℝ)+2
  let T := 4*X^(1+δ/2)
  2*(T+50*n)+1 ≤ X^(1+δ) ∧
    T + (12*(cutoff n N b : ℝ)+26)*n ≤ X^(1+δ)

theorem envelope_le {N R : ℕ} (hL : 1 ≤ Real.log ((N:ℝ)+2))
    (hd : (Nat.clog 2 N : ℝ) + 1 ≤ Real.log ((N:ℝ)+2)^2)
    (hr : (R:ℝ) ≤ Real.log ((N:ℝ)+2)^4) :
    (envelope N R : ℝ) ≤ 36 * Real.log ((N:ℝ)+2)^8 * ((N:ℝ)+2) := by
  let L := Real.log ((N:ℝ)+2)
  have h1 : (R:ℝ)+3 ≤ 4 * L^4 := by linarith [show 1 ≤ L^4 from one_le_pow₀ hL]
  have h2 : (Nat.clog 2 N : ℝ)+3 ≤ 3*L^2 := by linarith [show 1 ≤ L^2 from one_le_pow₀ hL]
  unfold envelope
  push_cast
  refine (mul_le_mul h1 (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  unfold L
  ring

theorem cutoff_le {n N b : ℕ} (hN : 2 ≤ N) (hn : n ≤ (N+2)^2) :
    cutoff n N b ≤ (b+5) * Nat.clog 2 N := by
  apply Nat.clog_le_of_le_pow
  have hs : N+2 ≤ N^2 := by
    have := Nat.mul_le_mul_right N hN
    rw [pow_two]
    omega
  calc
    _ ≤ (N^2)^2 * N^(b+1) := Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_left hs 2))
    _ = N^(b+5) := by rw [← pow_mul,← pow_add,show 2*2+(b+1) = b+5 by omega]
    _ ≤ _ := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem overhead (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, (R:ℝ) ≤ Real.log ((N:ℝ)+2)^4 →
      ∀ n ≤ envelope N R, Allowance N b n δ := by
  let C : ℝ := 12*((b:ℝ)+5)+100
  have hc : 100 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) b]
  have ht : Tendsto (fun N : ℕ => (N : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,depth_eventually,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow 36 8 (δ := 1) one_pos,polylog_le_rpow (C*36) 10 (δ := δ/2) (by linarith),
    polylog_le_rpow 10 0 (δ := δ/2) (by linarith)] with N hN hd hL hh hpoly h8
  intro R hr n hn
  let X := (N:ℝ)+2
  let L := Real.log X
  have hx : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hx' := zero_lt_one.trans_le hx
  change 1 ≤ L at hL
  have hu : (n:ℝ) ≤ 36*L^8*X :=
    (Nat.cast_le.mpr hn).trans (envelope_le hL (hd _ le_rfl) hr)
  rw [Real.rpow_one] at hh
  have hu' : n ≤ (N+2)^2 := by
    have hv : (n : ℝ) ≤ X^2 := hu.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hh hx'.le)
    unfold X at hv
    exact_mod_cast hv
  have hd' : (cutoff n N b : ℝ) ≤ ((b:ℝ)+5)*L^2 := by
    have hh' : (Nat.clog 2 N : ℝ) ≤ L^2 := by linarith [hd _ le_rfl]
    have ht' := (Nat.cast_le (α := ℝ)).mpr (cutoff_le (b := b) hN hu')
    push_cast at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_left hh' (by positivity))
  let Y := X^(1+δ/2)
  have hY : 1 ≤ Y := Real.one_le_rpow hx (by linarith)
  have hcost : (12*(cutoff n N b:ℝ)+100)*n ≤ Y := by
    have hcoeff : 12*(cutoff n N b:ℝ)+100 ≤ C*L^2 := by
      unfold C
      linarith [show 1 ≤ L^2 from one_le_pow₀ hL]
    calc
      _ ≤ (C*L^2)*(36*L^8*X) := mul_le_mul hcoeff hu (by positivity)
        (mul_nonneg (by linarith) (sq_nonneg _))
      _ = (C*36*L^10)*X := by ring
      _ ≤ X^(δ/2)*X := mul_le_mul_of_nonneg_right hpoly hx'.le
      _ = Y := by unfold Y; rw [add_comm,Real.rpow_add hx',Real.rpow_one]
  have hlarge : 10 * Y ≤ X^(1+δ) := by
    rw [pow_zero,mul_one] at h8
    refine (mul_le_mul_of_nonneg_right h8 (zero_le_one.trans hY)).trans_eq ?_
    unfold Y
    rw [← Real.rpow_add hx',show δ/2+(1+δ/2) = 1+δ by ring]
  change 2*(4*Y+50*n)+1 ≤ X^(1+δ) ∧ 4*Y + (12*(cutoff n N b:ℝ)+26)*n ≤ X^(1+δ)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (cutoff n N b)) (Nat.cast_nonneg (α := ℝ) n)]

theorem scaled_overhead (b r d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ N^d, ∀ n ≤ envelope N (scaledRounds N r A), Allowance N b n δ := by
  filter_upwards [overhead b hδ, scaledRounds_eventually r d] with N ho hr
  exact fun A hA => ho _ (hr A hA)

theorem ordinary_overhead (b r d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ N^d, ∀ n ≤ envelope N (trialRounds N r A), Allowance N b n δ := by
  filter_upwards [overhead b hδ,trialRounds_eventually r d,depth_eventually] with N ho hr hd
  intro A hA
  apply ho
  have h : 1 ≤ Real.log ((N:ℝ)+2)^2 := by linarith [hd _ le_rfl,Nat.cast_nonneg (α := ℝ) (Nat.clog 2 N)]
  have hl : 0 ≤ Real.log ((N:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hh : 1 ≤ Real.log ((N:ℝ)+2) := by nlinarith
  exact (hr A hA).trans (pow_le_pow_right₀ hh (by decide))

end GraphicMI.Sampling
