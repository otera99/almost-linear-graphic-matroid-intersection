module

public import GraphicMI.FlowTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Charging a solver call by its local network size

The global parameter N controls capacities, costs and the largest number
of arcs. The factor linear in the number of vertices and arcs is retained
for summing the costs of separate calls on disjoint subproblems.
-/

@[expose] public section

namespace GraphicMI

open Filter Topology MinCostFlow WordRAM

def localSize (I : Instance) := I.n + I.m + 2

private theorem charge_local {K C η X : ℝ} {d : ℕ} {ε : ℕ → ℝ}
    (hx : 1 ≤ X) (hL : 1 ≤ Real.log X) (hC : 1 ≤ C) (hη : 0 < η)
    (hε : ∀ m : ℕ, ((m : ℝ) + 2) ^ (1 + ε m) ≤ C * ((m : ℝ) + 2) ^ (1 + η))
    (I : Instance) (hm : (I.m : ℝ) + 2 ≤ X ^ 2)
    (hu : (I.maxCapacity : ℝ) + 2 ≤ X ^ d) (hc : (I.maxCost : ℝ) + 2 ≤ X ^ d) :
    timeBound K ε I ≤
      (localSize I : ℝ) * X ^ (2 * η) * ((|K| + C * d ^ 2) * Real.log X ^ 2) := by
  let s := (localSize I : ℝ)
  let L := Real.log X
  have hcn : 0 ≤ C := zero_le_one.trans hC
  have hxn : 0 ≤ X := zero_le_one.trans hx
  have hln : 0 ≤ L := zero_le_one.trans hL
  have hn : (I.n : ℝ) ≤ s := Nat.cast_le.mpr (by unfold localSize; omega)
  have hs : (I.m : ℝ) + 2 ≤ s := by
    unfold s localSize
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) I.n]
  have hsn : 0 ≤ s := (Nat.cast_nonneg _).trans hn
  have he : ((I.m : ℝ) + 2) ^ (1 + ε I.m) ≤ C * (s * X ^ (2 * η)) := by
    apply (hε I.m).trans
    apply mul_le_mul_of_nonneg_left _ hcn
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_mul hxn, Real.rpow_two]
    exact mul_le_mul hs (Real.rpow_le_rpow (by positivity) hm hη.le) (by positivity) hsn
  have log_bounds (a : ℕ) (ha : (a : ℝ) + 2 ≤ X ^ d) :
      0 ≤ Real.log ((a : ℝ) + 2) ∧ Real.log ((a : ℝ) + 2) ≤ d * L := by
    refine ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a]), ?_⟩
    unfold L
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ha
  obtain ⟨hu₀, hu'⟩ := log_bounds _ hu
  obtain ⟨hc₀, hc'⟩ := log_bounds _ hc
  have h₁ : K * I.n ≤ |K| * (s * X ^ (2 * η)) * L ^ 2 := by
    have hle := hn.trans (le_mul_of_one_le_right hsn (Real.one_le_rpow hx (by positivity : 0 ≤ 2 * η)))
    have h := mul_le_mul (le_abs_self K) hle (Nat.cast_nonneg _) (abs_nonneg K)
    exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have h₂ := mul_le_mul (mul_le_mul he hu' hu₀ (by positivity)) hc' hc₀ (by positivity)
  refine (add_le_add h₁ h₂).trans_eq ?_
  change _ = s * X ^ (2 * η) * ((|K| + C * (d : ℝ) ^ 2) * L ^ 2)
  ring

/-- Uniform even for tiny calls with costs polynomial in the global N.
No monotonicity of the little-o exponent is assumed. -/
theorem local_flow_time (K : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (B : ℝ) (d j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Instance, Fits N B d I →
      Real.log ((N : ℝ) + 2) ^ j * timeBound K ε I ≤
        (localSize I : ℝ) * ((N : ℝ) + 2) ^ δ := by
  let η := δ / 4
  have hη : 0 < η := by unfold η; positivity
  have hslack : 0 < δ - 2 * η := by unfold η; linarith
  obtain ⟨C, hC, hb⟩ := uniform_exponent ε hε hη
  let D := |K| + C * (d : ℝ) ^ 2
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow B 1 (δ := 1) one_pos, polylog_le_rpow D (j + 2) hslack] with N hL hs hlog
  intro I hI
  let X := (N : ℝ) + 2
  change 1 ≤ Real.log X at hL
  have hx : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp := zero_lt_one.trans_le hx
  rw [pow_one, Real.rpow_one] at hs
  have hm : (I.m : ℝ) + 2 ≤ X ^ 2 := by
    rw [sq]
    exact hI.2.1.trans (mul_le_mul_of_nonneg_left hs hp.le)
  have h := charge_local (K := K) hx hL hC hη hb I hm hI.2.2.1 hI.2.2.2
  calc
    _ ≤ Real.log X ^ j * ((localSize I : ℝ) * X ^ (2 * η) * (D * Real.log X ^ 2)) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hL) _)
    _ = (localSize I : ℝ) * (X ^ (2 * η) * (D * Real.log X ^ (j + 2))) := by rw [pow_add]; ring
    _ ≤ (localSize I : ℝ) * (X ^ (2 * η) * X ^ (δ - 2 * η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog
        (Real.rpow_nonneg hp.le _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Real.rpow_add hp, add_sub_cancel]

end GraphicMI
