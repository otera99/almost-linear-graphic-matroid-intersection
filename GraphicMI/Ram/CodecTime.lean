module

public import GraphicMI.Ram.RunnerTime
public import GraphicMI.Ram.EncodeInstance
public import GraphicMI.Ram.ReadFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Accounting for encoding the network and reading its flow in addition
to the runner's own work. The reserve is independent of the host word
constant, which is fixed before the asymptotic threshold. -/

@[expose] public section
namespace GraphicMI.Ram
open Filter Topology WordRAM MinCostFlow

def reserve (I : Instance) (N : ℕ) := localSize I * (bits N)^2

def readTime (I : Instance) (w : ℕ) := (30*w+75)*I.m + 100

def chargeTime (Q : Program) (c t : ℕ) (I : Instance) (args : List Expr) (N : ℕ) :=
  runnerCost Q c t I.encode args + reserve I N

theorem codec_bound {N H d w : ℕ} {B : ℝ} {I : Instance} (hv : I.IsValid)
    (hf : Fits N B d I) (hw : w ≤ H * bits N) :
    encodeTime I w + readTime I w ≤ localSize I * ((2000*(H+d+1)) * bits N) := by
  have hl := length_of_fits hv hf
  have h₁ : (fields I).length ≤ 5 * localSize I := by rw [fields_length I hv,localSize]; omega
  have h₂ : I.m ≤ localSize I := by unfold localSize; omega
  have h₃ : 1 ≤ localSize I := by unfold localSize; omega
  have hb : 1 ≤ bits N := Nat.succ_pos _
  have hx := Nat.mul_le_mul_left (localSize I) hb
  have hsize : localSize I ≤ localSize I * bits N := by simpa using hx
  have hw' := Nat.mul_le_mul_left (localSize I) hw
  have hw'' := Nat.le_mul_of_pos_left w h₃
  have ha := Nat.mul_le_mul_left (12*w+133) h₁
  have hm := Nat.mul_le_mul_left (30*w+75) h₂
  unfold encodeTime readTime
  nlinarith only [ha,hm,hl,h₃,hsize,hw',hw'',Nat.zero_le (localSize I * (H * bits N)),
    Nat.zero_le (localSize I * (d * bits N))]

theorem codec_eventually (H d : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Instance, I.IsValid → Fits N B d I →
      ∀ w ≤ H * bits N, encodeTime I w + readTime I w ≤ reserve I N := by
  filter_upwards [eventually_ge_atTop (2^(2000*(H+d+1)))] with N hN
  intro I hv hf w hw
  have hb : 2000*(H+d+1) ≤ bits N := by
    unfold bits
    exact (Nat.le_log_of_pow_le (by decide) (hN.trans (Nat.le_add_right N 2))).trans
      (Nat.le_succ _)
  refine (codec_bound hv hf hw).trans ?_
  rw [reserve,pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)

def Available (I : Instance) (N : ℕ) : Prop :=
  I.IsValid ∧ ∀ w ≤ bits N / 4000 * bits N, encodeTime I w + readTime I w ≤ reserve I N

theorem available_eventually (B : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Instance, I.IsValid → Fits N B d I → Available I N := by
  filter_upwards [eventually_ge_atTop (2^(4000*(d+1)))] with N hN
  intro I hv hf
  refine ⟨hv,fun w hw => ?_⟩
  have hb : 4000*(d+1) ≤ bits N := by
    unfold bits
    exact (Nat.le_log_of_pow_le (by decide) (hN.trans (Nat.le_add_right N 2))).trans
      (Nat.le_succ _)
  refine (codec_bound hv hf hw).trans ?_
  rw [reserve,pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem host_limit (H : ℕ) :
    ∀ᶠ N : ℕ in atTop, H * bits N ≤ bits N / 4000 * bits N := by
  filter_upwards [eventually_ge_atTop (2^(4000*H))] with N hN
  have hb : 4000*H ≤ bits N := by
    unfold bits
    exact (Nat.le_log_of_pow_le (by decide) (hN.trans (Nat.le_add_right N 2))).trans
      (Nat.le_succ _)
  exact Nat.mul_le_mul_right _ (by omega)

theorem charge_time (Q : Program) (args : List Expr) (c : ℕ)
    (K : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (B : ℝ) (d j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Instance, I.IsValid → Fits N B d I →
      ∀ t : ℕ, (t : ℝ) ≤ timeBound K ε I →
      Real.log ((N : ℝ) + 2) ^ j * (chargeTime Q c t I args N : ℝ) ≤
        (localSize I : ℝ) * ((N : ℝ) + 2) ^ δ := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [runner_time Q args c K ε hε B d (j+1) hδ,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 2),
    polylog_le_rpow 18 (j+2) hδ] with N hr hL hp
  intro I hv hf t ht'
  let X := (N : ℝ) + 2
  let L := Real.log X
  change 2 ≤ L at hL
  have hL' : 0 ≤ L := by linarith
  have h₁ : 2 * (L^j * (runnerCost Q c t I.encode args : ℝ)) ≤ (localSize I : ℝ) * X^δ := by
    refine le_trans ?_ (hr I hv hf t ht')
    rw [pow_succ]
    exact (mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) (pow_nonneg hL' _)
      |>.trans_eq (mul_assoc _ _ _).symm)
  have h₂ : 2 * (L^j * (reserve I N : ℝ)) ≤ (localSize I : ℝ) * X^δ := by
    rw [reserve,Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ 2 * (L^j * ((localSize I : ℝ) * (3*L)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (bits_log N (by change 1 ≤ L; linarith)) _) (Nat.cast_nonneg _))
          (pow_nonneg hL' _)) (by norm_num)
      _ = (localSize I : ℝ) * (18 * L^(j+2)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  rw [chargeTime,Nat.cast_add,mul_add]
  change L ^ j * _ + L ^ j * _ ≤ _ * X ^ δ
  linarith

end GraphicMI.Ram
