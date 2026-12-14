module

public import GraphicMI.Ram.PairEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The root is charged once and the two recursive subtrees by total
edge occurrences per depth. The unit label arrays and publication
columns use the original input length. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM WordRAM.Sep Fresh.Driver ScaledTrial ColorPublisher
open scoped ENNReal

set_option maxHeartbeats 1400000

variable {m i n r N b d A w k l j D c ℓ t u v z : ℕ} {B X : ℝ≥0∞}
  {Q : Program} {δ : ℝ}

theorem count_le (hi : i ≤ m) (hk : k+l ≤ 2*(m+1)) :
    (Sampling.rounds N b A+2)*Fresh.pairBudget i N k l ≤
      (Sampling.rounds N b A+3)*((Nat.clog 2 N+3)^2*(m+2)) := by
  apply Nat.mul_le_mul (by omega)
  unfold Fresh.pairBudget
  nlinarith [Nat.mul_le_mul_left (Nat.clog 2 N) hi,Nat.zero_le (Nat.clog 2 N^2*m),
    Nat.sub_le k 1,Nat.sub_le l 1]

theorem scale_le (hi : i ≤ m) (hk : k+l ≤ 2*(m+1)) :
    Machine.pairUnits N i k l + (i+1) ≤ 8*(Ram.bits N+1)*(m+1) := by
  have hh := Nat.mul_le_mul (PackingBudget.depth N) hi
  unfold Machine.pairUnits
  nlinarith

theorem outside (h : ForestRound.Ready Q c D N b d ℓ w δ)
    (hm : m ≤ N) (hi : i ≤ m) (hk : k+l ≤ 2*(m+1)) :
    PackingRoot.launchCost m i b w + 500 + argsSize rootArgs +
      (UnitEnv.time m+1+argsSize initArgs) + (pairTime m k l+1+argsSize guardArgs) +
      (argsSize args+6) ≤ 1000000*(m+1)*Ram.bits N^3+1000*w+1000*b := by
  have h₀ : argsSize rootArgs + argsSize initArgs + argsSize guardArgs + argsSize args ≤ 300 :=
    by decide
  have hz : 1 ≤ Ram.bits N := Nat.succ_pos _
  have hw : w ≤ Ram.bits N * Ram.bits N :=
    h.high.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have hb : b ≤ w := (show b ≤ 2*b+d+20 by omega).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h.setup)
  have h1 : Raw.multiplier b (Ram.bits N) ≤ 60000*(Ram.bits N)^2 := by
    unfold Raw.multiplier
    nlinarith
  have h2 := (Raw.extra_le (b := b) hm hi hw).trans (Nat.mul_le_mul_right (m+1)
    (Nat.mul_le_mul_right (Ram.bits N) h1))
  rw [show 60000*Ram.bits N^2*Ram.bits N*(m+1) = 60000*(m+1)*Ram.bits N^3 by ring] at h2
  have h3 := Nat.le_mul_of_pos_right (m+1) (Nat.pow_pos (n := 3) hz)
  unfold Raw.extra Raw.launchCost Normalize.total at h2
  unfold PackingRoot.launchCost ScaledTrial.headerTime UnitEnv.time pairTime
  rw [Nat.mul_assoc 60000] at h2
  rw [Nat.mul_assoc 1000000]
  omega

theorem total (h : ForestRound.Ready Q c D N b d ℓ w δ)
    (hm : m ≤ N) (hi : i ≤ m) (hk : k+l ≤ 2*(m+1))
    (h₁ : (u:ℝ≥0∞) ≤ (UnitEnv.time m:ℝ≥0∞)+1+argsSize initArgs)
    (h₂ : (v:ℝ≥0∞) ≤ B + (X+300)*(Machine.pairUnits N i k l:ℝ≥0∞) +
      X*((i+1:ℕ):ℝ≥0∞) + ((PackingRoot.launchCost m i b w+500:ℕ):ℝ≥0∞) + argsSize rootArgs)
    (h₃ : (z:ℝ≥0∞) ≤ (pairTime m k l:ℝ≥0∞)+1+argsSize guardArgs)
    (ht : (X+300)*((8*(Ram.bits N+1)*(m+1):ℕ):ℝ≥0∞) +
      ((1000000*(m+1)*Ram.bits N^3+1000*w+1000*b:ℕ):ℝ≥0∞) ≤ (t:ℝ≥0∞)) :
    ((argsSize args+(u+(v+(z+2+1)+1)+1)+1:ℕ):ℝ≥0∞) ≤ t+B := by
  have hu : u ≤ UnitEnv.time m+1+argsSize initArgs := by exact_mod_cast h₁
  have hz : z ≤ pairTime m k l+1+argsSize guardArgs := by exact_mod_cast h₃
  have hs : (X+300)*(Machine.pairUnits N i k l:ℝ≥0∞)+X*((i+1:ℕ):ℝ≥0∞) ≤
      (X+300)*((8*(Ram.bits N+1)*(m+1):ℕ):ℝ≥0∞) := by
    refine le_trans ?_ (mul_le_mul_right (Nat.cast_le.mpr (scale_le (N := N) hi hk)) (X+300))
    conv_rhs => rw [Nat.cast_add,mul_add]
    exact add_le_add le_rfl (mul_le_mul_left (show X ≤ X+300 from le_self_add) _)
  have ht' : PackingRoot.launchCost m i b w+500+argsSize rootArgs+(u+z+(argsSize args+6)) ≤
      1000000*(m+1)*Ram.bits N^3+1000*w+1000*b := by
    have := outside h hm hi hk
    omega
  have he : argsSize args+(u+(v+(z+2+1)+1)+1)+1 = v+(u+z+(argsSize args+6)) := by omega
  rw [he,Nat.cast_add,add_comm (t:ℝ≥0∞)]
  refine (add_le_add_left h₂ _).trans (le_trans ?_ (add_le_add_right ht _))
  simp only [add_assoc]
  apply add_le_add le_rfl
  rw [← add_assoc]
  refine add_le_add hs ?_
  rw [← add_assoc,← Nat.cast_add,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end GraphicMI.Ram.PairEntry
