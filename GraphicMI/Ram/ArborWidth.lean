module

public import GraphicMI.Ram.PackingBudget
public import GraphicMI.Ram.RepeatBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Binary search invokes logarithmically many packing trials. Its
unconditional sampling cap and deterministic work both fit inside the
same small exponent, even for a fixed supplied minimum padding size. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open Filter Sampling

variable {m N b t z T Z : ℕ} {δ : ℝ}

theorem work_bound (hm : m ≤ N) (hδ : 0 < δ)
    (hl : 1 ≤ Real.log ((N:ℝ)+2))
    (hpoly : 100000000 * Real.log ((N:ℝ)+2)^3 ≤ ((N:ℝ)+2)^(δ/4))
    (ht : t ≤ (Nat.clog 2 m+3)*(T + 1000000*(m+1)*Ram.bits N^2))
    (hz : z ≤ (Nat.clog 2 m+2)*Z)
    (hu : ((T+50*Z:ℕ):ℝ) ≤ 2*((m:ℝ)+1)*((N:ℝ)+2)^(δ/4)) :
    ((t+50*z:ℕ):ℝ) ≤ ((m:ℝ)+1)*((N:ℝ)+2)^(δ/2) := by
  let X := (N:ℝ)+2
  let L := Real.log X
  let Y := X^(δ/4)
  let a := (m:ℝ)+1
  change 1 ≤ L at hl
  have hX : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by linarith)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : (Ram.bits N:ℝ) ≤ 3*L := bits_log N hl
  have hc : (Nat.clog 2 m:ℝ)+3 ≤ 6*L := by
    have h : Nat.clog 2 m ≤ Ram.bits N := (PackingBudget.depth m).trans
      (Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right hm 2)))
    linarith [(Nat.cast_le (α := ℝ)).mpr h]
  have h₀ : (((t+50*z:ℕ):ℝ)) ≤ ((Nat.clog 2 m:ℝ)+3)*
      (((T+50*Z:ℕ):ℝ) + 1000000*a*(Ram.bits N:ℝ)^2) := by
    unfold a
    exact_mod_cast (show t+50*z ≤ (Nat.clog 2 m+3) *
      (T+50*Z+1000000*(m+1)*Ram.bits N^2) by nlinarith)
  refine h₀.trans ?_
  have h₁ : (6*L)*(2*a*Y+1000000*a*(3*L)^2) ≤ a*Y*Y := by
    have hL3 : L ≤ L^3 := le_self_pow₀ hl (by decide)
    have hY' : 0 ≤ Y := zero_le_one.trans hY
    have h₃ : 12*L*Y + 54000000*L^3 ≤ Y*Y := by
      calc
        _ ≤ (12*L^3)*Y + 54000000*L^3*Y :=
          add_le_add (by gcongr)
            (le_mul_of_one_le_right (by positivity) hY)
        _ ≤ (100000000*L^3)*Y := by nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans hl) 3) hY']
        _ ≤ _ := mul_le_mul_of_nonneg_right hpoly hY'
    refine le_trans ?_ (show a*(12*L*Y+54000000*L^3) ≤ a*Y*Y by
      rw [mul_assoc a Y]; exact mul_le_mul_of_nonneg_left h₃ ha)
    exact le_of_eq (by ring)
  have h₂ := (mul_le_mul hc (add_le_add hu
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2)
      (mul_nonneg (by norm_num) ha))) (by positivity) (by positivity)).trans h₁
  refine h₂.trans_eq ?_
  change a*X^(δ/4)*X^(δ/4) = a*X^(δ/2)
  rw [mul_assoc,←Real.rpow_add (zero_lt_one.trans_le hX),show δ/4+δ/4=δ/2 by ring]

theorem allowance (hm : m ≤ N) (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : 1 ≤ Real.log ((N:ℝ)+2))
    (hpoly : (36*((b:ℝ)+5)+200)*Real.log ((N:ℝ)+2)^1 ≤ ((N:ℝ)+2)^(δ/2))
    (h : ((t+50*z:ℕ):ℝ) ≤ ((m:ℝ)+1)*((N:ℝ)+2)^(δ/2)) :
    Allowance N b z δ := by
  let X := (N:ℝ)+2
  let L := Real.log X
  let Y := X^(1+δ/2)
  have hX : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hx := zero_lt_one.trans_le hX
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by linarith)
  have hy := zero_le_one.trans hY
  have hz : (z:ℝ) ≤ Y := by
    have h₀ : (m:ℝ)+1 ≤ X := by unfold X; exact_mod_cast (show m+1 ≤ N+2 by omega)
    refine (Nat.cast_le.mpr (by omega : z ≤ t+50*z)).trans (h.trans ?_)
    unfold Y
    rw [Real.rpow_add hx,Real.rpow_one]
    exact mul_le_mul_of_nonneg_right h₀ (Real.rpow_nonneg hx.le _)
  have hz' : z ≤ (N+2)^2 := by
    have h₂ : (z:ℝ) ≤ X^2 := hz.trans ((Real.rpow_le_rpow_of_exponent_le hX
      (show 1+δ/2 ≤ ((2:ℕ):ℝ) by push_cast; linarith)).trans_eq (Real.rpow_natCast _ _))
    unfold X at h₂
    exact_mod_cast h₂
  have hc : (cutoff z N b:ℝ) ≤ ((b:ℝ)+5)*(3*L) := by
    have hu := (Nat.cast_le (α := ℝ)).mpr (cutoff_le (b := b) hN hz')
    push_cast at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (((Nat.cast_le (α := ℝ)).mpr (PackingBudget.depth N)).trans (bits_log N hl)) (by positivity))
  rw [pow_one] at hpoly
  change 1 ≤ L at hl
  change (36*((b:ℝ)+5)+200)*L ≤ X^(δ/2) at hpoly
  have hbig : (12*(cutoff z N b:ℝ)+200)*Y ≤ X^(1+δ) := by
    refine (mul_le_mul_of_nonneg_right (by linarith : 12*(cutoff z N b:ℝ)+200 ≤ X^(δ/2))
      hy).trans_eq ?_
    unfold Y
    rw [←Real.rpow_add hx,show δ/2+(1+δ/2) = 1+δ by ring]
  have hc' := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (cutoff z N b))
  change 2*(4*Y+50*z)+1 ≤ X^(1+δ) ∧ 4*Y+(12*(cutoff z N b:ℝ)+26)*z ≤ X^(1+δ)
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (cutoff z N b)) hy]
  · linarith

end GraphicMI.Ram.ArborEntry
