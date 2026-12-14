module

public import GraphicMI.Ram.PackingRootProgram
public import GraphicMI.Ram.ScaledPairRun
public import GraphicMI.Ram.NodeBudget
import Mathlib.Tactic.Ring

/-! One input allocation slot and three slots per scaled round.
The cost includes all argument evaluations and both call boundaries. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup Normalize Fresh.Driver
open Raw (Addr)
open ScaledTrial.Node (stride charge)
open scoped ENNReal

variable {Q : Program} {c D N b d ℓ w j A k l m i : ℕ} {δ : ℝ} {x : Addr}

theorem start_le (h : ForestRound.Ready Q c D N b d ℓ w δ)
    (hm : m ≤ N) (hi : i ≤ m) (hA : A ≤ N^d)
    (hx : x.base ≤ frontier N (ForestRound.exponent D) j) :
    (callAddr x m i N b A).start ≤ frontier N (ForestRound.exponent D) (j+1) := by
  have hN := h.allow.1
  have ht : Sampling.rounds N b A ≤ (N+2)^4 := by
    rw [Sampling.rounds,Nat.sub_add_cancel (ForestRound.scaled_positive hN b A)]
    exact (le_max_right _ _).trans (h.horizon A hA)
  have hsmall : 36*m+41*i+Sampling.rounds N b A+23 ≤ 2^(ForestRound.exponent D*Ram.bits N) := by
    calc
      _ ≤ 128*(N+2)^4 := by
        have hN' : N+2 ≤ (N+2)^4 := Nat.le_self_pow (by decide) _
        omega
      _ ≤ (N+2)^7*(N+2)^4 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 7)
      _ = (N+2)^(7+4) := (pow_add _ _ _).symm
      _ ≤ (N+2)^ForestRound.exponent D :=
        Nat.pow_le_pow_right (by omega) (by unfold ForestRound.exponent; omega)
      _ ≤ _ := below N _
  rw [next,frontier,Nat.succ_mul j]
  unfold frontier at hx
  omega

theorem sample_cost {t u : ℕ} {B : ℝ≥0∞}
    (ht : Real.log ((N:ℝ)+2)^ℓ * (t:ℝ) ≤ (i+1:ℝ)*((N:ℝ)+2)^δ)
    (hu : (u : ℝ≥0∞) ≤ B + ((pairTime i+t+100+argsSize Arg.call:ℕ):ℝ≥0∞)) :
    (u : ℝ≥0∞) ≤ B + charge N b w ℓ δ * ((i+1:ℕ):ℝ≥0∞) := by
  refine hu.trans (add_le_add le_rfl (ScaledTrial.Node.charge_bound ht ?_))
  have := Arg.call_size
  rw [Nat.mul_succ,Nat.add_mul]
  unfold pairTime
  omega

theorem body_cost {u v z : ℕ} {B T S U L : ℝ≥0∞}
    (h₁ : u ≤ launchCost m i b w + 14) (h₂ : (v:ℝ≥0∞) ≤ B + L)
    (h₃ : (z:ℝ≥0∞) ≤ T + argsSize Arg.verify) (h : B + T ≤ S + U + 160) :
    ((u+(v+(z+2+1)+1)+1 : ℕ) : ℝ≥0∞)+1 ≤
      S + U + L + ((launchCost m i b w + 500:ℕ):ℝ≥0∞) := by
  have hh : argsSize Arg.verify + 160 + (u+6) ≤ launchCost m i b w + 500 := by
    have := Arg.verify_size
    omega
  calc
    _ = (v:ℝ≥0∞) + z + ((u+6:ℕ):ℝ≥0∞) := by
      rw [← Nat.cast_succ,← Nat.cast_add,← Nat.cast_add]
      congr 1
      omega
    _ ≤ B+L + (T+argsSize Arg.verify) + ((u+6:ℕ):ℝ≥0∞) :=
      add_le_add (add_le_add h₂ h₃) le_rfl
    _ = (B+T) + (L+argsSize Arg.verify+((u+6:ℕ):ℝ≥0∞)) := by ac_rfl
    _ ≤ (S+U+160) + (L+argsSize Arg.verify+((u+6:ℕ):ℝ≥0∞)) := add_le_add h le_rfl
    _ = S+U+L+((argsSize Arg.verify + 160 + (u+6):ℕ):ℝ≥0∞) := by push_cast; ring
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.mpr hh)

end GraphicMI.Ram.PackingRoot
