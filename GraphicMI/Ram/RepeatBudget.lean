module

public import GraphicMI.Ram.RepeatGuarantee
public import GraphicMI.SamplingJoint
public import GraphicMI.SamplingEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The restart interface at the model's standard input-dependent word
size. The same bound applies to expected work and high-probability work. -/

@[expose] public section
namespace GraphicMI.Ram.Repeat

open Filter WordRAM Sampling
open scoped ENNReal

variable {β : Type*} {xs : List ℕ} {encode : β → List ℕ} {len : Expr}
  {N W D stride T f n b k e t γ m : ℕ} {p : Program} {trial : Stmt} {A : Attempt β}
  {c : Cost} {valid : β → Prop} {δ : ℝ}

def upper (γ e : ℕ) := γ * (2*(e+1) + 16)

theorem le_upper (γ e : ℕ) : γ ≤ upper γ e := Nat.le_mul_of_pos_right _ (by omega)

theorem interval (hN : N ∈ xs) (hs : xs.length ≤ 8*(N+2))
    (hx : ∀ v ∈ xs, v ≤ (N+2)^(e+1)) (γ : ℕ) :
    γ * Ram.bits N ≤ wordSize γ xs ∧ wordSize γ xs ≤ upper γ e * Ram.bits N := by
  constructor
  · have hy : N+2 ≤ xs.length + xs.foldr max 0 + 2 :=
      Nat.add_le_add_right ((le_fold_max hN).trans (Nat.le_add_left _ _)) _
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right hy))
  · apply word_bound γ N (e+1)
    have hmax := fold_max_le hx
    have hs' := hs.trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow (by omega : e+1 ≠ 0) _))
    generalize (N+2)^(e+1) = z at hmax hs' ⊢
    nlinarith

theorem room (hN : N ∈ xs) (hs : xs.length ≤ 8*(N+2))
    (hc : 1 ≤ γ) (hd : 4 ≤ D) (hstride : 1 ≤ stride)
    (hslots : 1+block D * stride ≤ (N+2)^1) :
    Room xs (wordSize γ xs) N D stride := by
  refine ⟨WordRAM.length_lt_two_pow_wordSize hc xs,?_,
    fun _ h => lt_two_pow_wordSize_of_mem hc h,?_,hslots⟩
  · have hp : 8 ≤ (N+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 3
    have hq : xs.length ≤ (N+2)^D := by
      refine (hs.trans (Nat.mul_le_mul_right _ hp)).trans ?_
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hd
    unfold frontier
    have h := hq.trans (below N D)
    omega
  · have hk := Nat.le_mul_of_pos_right (block D) hstride
    have hmax := le_fold_max hN
    have hpow := Nat.le_self_pow (by omega : γ ≠ 0) (xs.length + xs.foldr max 0 + 2)
    have hl := WordRAM.pow_lt_two_pow_wordSize hc xs
    rw [pow_one] at hslots
    omega

theorem slots_eventually (b e D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ U ≤ N^e,
      1+block D*(1+3*(trialRounds N b U-1)+6) ≤ (N+2)^1 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [trialRounds_eventually b e,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow (10*block D+1) 3 (δ := 1) one_pos] with N h hl hp
  intro U hu
  rw [Real.rpow_one] at hp
  rw [pow_one]
  have h1 : 1 ≤ Real.log ((N : ℝ)+2)^3 := one_le_pow₀ hl
  have h2 := mul_le_mul_of_nonneg_left (h U hu) (Nat.cast_nonneg (α := ℝ) (block D))
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (block D))
  have h4 : (1:ℝ)+block D*(1+3*(trialRounds N b U : ℝ)+6) ≤ (N:ℝ)+2 := by linarith
  refine le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) _) _)) _) ?_
  exact_mod_cast h4

noncomputable def limit (N : ℕ) (δ : ℝ) := ENNReal.ofReal (((N:ℝ)+2)^(1+δ))

theorem slack (hL : 1000 ≤ ((N:ℝ)+2)^(δ/2)) (hm : m ≤ N)
    (hh : t+overhead xs len ≤ 1000*(N+2))
    (ht : ((T+50*n : ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^(δ/2)) :
    ((T+t+overhead xs len : ℕ):ℝ≥0∞) ≤ ENNReal.ofReal (4*((N:ℝ)+2)^(1+δ/2)) := by
  have hx : 0 < (N:ℝ)+2 := by positivity
  have hy : (m+1:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast (show m+1 ≤ N+2 by omega)
  have h₁ := ht.trans (mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hx.le _))
  have h₂ : ((t+overhead xs len : ℕ):ℝ) ≤ ((N:ℝ)+2)*((N:ℝ)+2)^(δ/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL hx.le)
    rw [mul_comm]
    exact_mod_cast hh
  have hx' := Real.rpow_nonneg hx.le (δ/2)
  have he : ((T+t+overhead xs len : ℕ):ℝ) ≤ 4*((N:ℝ)+2)^(1+δ/2) := by
    rw [Real.rpow_add hx,Real.rpow_one]
    push_cast at *
    linarith [mul_nonneg hx.le hx',Nat.cast_nonneg (α := ℝ) n]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal he

theorem fast (hp : Step xs encode len W N D stride (T+t) p trial A c)
    (h : Room xs W N D stride) (hcopy : p.HasAt f [copyWords])
    (he : p.procs[0]? = some (entry D f trial len))
    (ha : Estimate A valid c n (N^(b+1))) (hN : 2 ≤ N)
    (hL : 1000 ≤ ((N:ℝ)+2)^(δ/2)) (hm : m ≤ N)
    (hh : t+overhead xs len ≤ 1000*(N+2))
    (ht : ((T+50*n : ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^(δ/2))
    (hall : Allowance N b n δ) :
    Guarantee W p xs encode valid (limit N δ) (limit N δ) ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  have hs := slack hL hm hh ht
  obtain ⟨h₁,h₂⟩ := hall.ennreal
  refine (guarantee hp h hcopy he ha hN).mono ?_ ?_ le_rfl
  · exact le_trans (by gcongr) h₁
  · exact le_trans (by gcongr) h₂

end GraphicMI.Ram.Repeat
