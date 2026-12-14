module

public import GraphicMI.Ram.Runner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of copying inputs and calling the linked solver is local in
the size of the current network, even with the global word-size budget. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM MinCostFlow Filter Topology

def overhead (Q : Program) (args : List Expr) (d D : ℕ) :=
  argsSize args + runnerScale Q * (3 * d + 11 + D + 1) + 1

theorem runner_expand (Q : Program) (args : List Expr) {c t D N d : ℕ}
    {B : ℝ} {I : Instance} (hv : I.IsValid) (hf : Fits N B d I)
    (hw : wordSize c I.encode ≤ D * bits N) :
    runnerCost Q c t I.encode args ≤ runnerScale Q * t +
      overhead Q args d D * (localSize I * bits N) := by
  have hb : 1 ≤ bits N := Nat.succ_pos _
  have hi : 1 ≤ localSize I := by unfold localSize; omega
  let Y := localSize I * bits N
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hi hb
  have hlen : I.encode.length ≤ (3*d+11) * Y := by
    apply (length_of_fits hv hf).trans
    unfold Y
    rw [mul_left_comm (3*d+11), add_mul, mul_assoc 3]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right 11 hb))
  have hw' : wordSize c I.encode ≤ D * Y := hw.trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hi))
  have hcost : t + I.encode.length + wordSize c I.encode + 1 ≤
      t + (3*d+11+D+1)*Y := by
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega
  unfold runnerCost
  refine (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right (argsSize args) hy)
    (Nat.mul_le_mul_left (runnerScale Q) hcost)) hy).trans_eq ?_
  unfold overhead Y
  ring

theorem bits_log (N : ℕ) (hL : 1 ≤ Real.log ((N : ℝ) + 2)) :
    (bits N : ℝ) ≤ 3 * Real.log ((N : ℝ) + 2) := by
  have hn : (2 : ℝ) ^ Nat.log 2 (N + 2) ≤ N + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 2 ≠ 0)
  have hl := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hl
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  norm_num at h
  unfold bits
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (N + 2))]

theorem runner_time (Q : Program) (args : List Expr) (c : ℕ)
    (K : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (B : ℝ) (d j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Instance, I.IsValid → Fits N B d I →
      ∀ t : ℕ, (t : ℝ) ≤ timeBound K ε I →
      Real.log ((N : ℝ) + 2) ^ j * (runnerCost Q c t I.encode args : ℝ) ≤
        (localSize I : ℝ) * ((N : ℝ) + 2) ^ δ := by
  let D := c * (2 * (d + 2) + 16)
  let C : ℝ := overhead Q args d D
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [parameters_of_fits B d, local_flow_time K ε hε B d (j+1) hδ,
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (max 1 (2 * (runnerScale Q : ℝ)))),
    polylog_le_rpow (6 * C) (j+1) hδ] with N hfit htime hl hpoly
  intro I hv hf t hrun
  let X := (N : ℝ) + 2
  let L := Real.log X
  change max 1 (2 * (runnerScale Q : ℝ)) ≤ L at hl
  obtain ⟨hL,hQ⟩ := max_le_iff.mp hl
  obtain ⟨hn,hm,hu,hc⟩ := hfit I hf
  have hw : wordSize c I.encode ≤ D * bits N :=
    word_bound c N (d+2) I.encode (encoding_bound I hv _ hn hm hu hc)
  have hd := runner_expand (t := t) Q args hv hf hw
  have h := (Nat.cast_le (α := ℝ)).mpr hd
  push_cast at h
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have h₁ : 2 * (L^j * ((runnerScale Q : ℝ) * t)) ≤ (localSize I : ℝ) * X^δ := by
    calc
      _ = L^j * ((2 * runnerScale Q) * (t : ℝ)) := by ring
      _ ≤ L^j * (L * timeBound K ε I) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hQ hrun (by positivity) hL0) (by positivity)
      _ = L^(j+1) * timeBound K ε I := by rw [pow_succ,mul_assoc]
      _ ≤ _ := htime I hf
  have h₂ : 2 * (L^j * (C * ((localSize I : ℝ) * bits N))) ≤ (localSize I : ℝ) * X^δ := by
    calc
      _ ≤ 2 * (L^j * (C * ((localSize I : ℝ) * (3*L)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (bits_log N hL) (by positivity)) hC) (by positivity)) (by norm_num)
      _ = (localSize I : ℝ) * ((6*C) * L^(j+1)) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hL0 j)).trans ?_
  change L^j * (_ + C * _) ≤ _ * X^δ
  rw [mul_add]
  linarith

end GraphicMI.Ram
