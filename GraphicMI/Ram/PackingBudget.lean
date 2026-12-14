module

public import GraphicMI.Ram.NodeBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform resource bounds for a whole recursive packing trial. Two
extra powers of the logarithm in the local solver absorb the depth and
rounding to an integer number of deterministic instructions. -/

@[expose] public section
namespace GraphicMI.Ram.PackingBudget
open WordRAM Filter ScaledTrial
open scoped ENNReal

set_option maxHeartbeats 1600000

structure Ready (Q : Program) (c D N b d ℓ w : ℕ) (δ : ℝ) : Prop where
  localRun : ForestRound.Ready Q c D N b d (ℓ+2) w δ
  stride : ∀ A ≤ N^d, 8*(Node.stride N b A+1) ≤ N
  cost : ∀ m A n : ℕ, A ≤ N^d →
    n ≤ (Sampling.rounds N b A+3)*((Nat.clog 2 N+3)^2*(m+2)) →
    ∃ t : ℕ,
    (Node.charge N b w (ℓ+2) δ+300)*((8*(Ram.bits N+1)*(m+1):ℕ):ℝ≥0∞) +
      ((1000000*(m+1)*Ram.bits N^3+1000*w+1000*b:ℕ):ℝ≥0∞) ≤ (t:ℝ≥0∞) ∧
    Real.log ((N:ℝ)+2)^ℓ * ((t+50*n:ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^δ

def Uniform : Prop :=
  ∃ Q : Program, Q.IsDeterministic ∧ ∃ c : ℕ,
    (∀ f s, s ∈ ForestRound.code Q c f → s.NoRand) ∧
    ∀ b d : ℕ, ∃ D : ℕ, ∀ ℓ H : ℕ, ForestRound.factor D b d ≤ H →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      ForestRound.factor D b d * Ram.bits N ≤ w → w ≤ H * Ram.bits N → Ready Q c D N b d ℓ w δ

theorem depth (N : ℕ) : Nat.clog 2 N ≤ Ram.bits N :=
  Nat.clog_le_of_le_pow ((Nat.le_add_right N 2).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)

variable {m n b w ℓ N A d c D : ℕ} {L E δ : ℝ} {Q : Program}

theorem sample_bound (hL : 1 ≤ L) (hE : 100000000*L^6 ≤ E)
    (hb : (Ram.bits N:ℝ) ≤ 3*L) (hr : (Sampling.rounds N b A:ℝ) ≤ L^4)
    (hn : n ≤ (Sampling.rounds N b A+3)*((Nat.clog 2 N+3)^2*(m+2))) :
    ((50*n:ℕ):ℝ) ≤ E*(m+1:ℝ) := by
  have hh : (Nat.clog 2 N:ℝ)+3 ≤ 6*L := by
    have ht := (Nat.cast_le (α := ℝ)).mpr (depth N)
    linarith
  have ht : (Sampling.rounds N b A:ℝ)+3 ≤ 4*L^4 := by
    linarith [one_le_pow₀ hL (n := 4)]
  have hm : (m:ℝ)+2 ≤ 2*(m+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_left 50 hn)
  push_cast at h' ⊢
  refine h'.trans ?_
  calc
    _ ≤ 50*(4*L^4*((6*L)^2*(2*(m+1:ℝ)))) := by gcongr
    _ = (14400*L^6)*(m+1:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hE) (by positivity)

theorem raw_bound (hL : 1 ≤ L) (hE : 100000000*L^6 ≤ E)
    (hb : (Ram.bits N:ℝ) ≤ 3*L) (hw : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (hs : TrialParams.width N b d ≤ w) :
    (headerTime b w+4300:ℕ) ≤ ⌈E⌉₊ ∧
    ((1000000*(m+1)*Ram.bits N^3+1000*w+1000*b:ℕ):ℝ) ≤ E*(m+1:ℝ) := by
  have hbw : b ≤ w := (show b ≤ 2*b+d+20 by omega).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hs)
  have hw' : (w:ℝ) ≤ (3*L)^2 := by
    have h := hw.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
    rw [sq]
    exact ((Nat.cast_le (α := ℝ)).mpr h).trans (by rw [Nat.cast_mul]; gcongr)
  have h2 : L^2 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
  have h3 : L^3 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
  have hb' : (b:ℝ) ≤ (3*L)^2 := ((Nat.cast_le (α := ℝ)).mpr hbw).trans hw'
  have hm : 1 ≤ (m+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil E)
    unfold headerTime TrialParams.time
    push_cast
    linarith [one_le_pow₀ hL (n := 6)]
  · push_cast
    have h1 : (1000:ℝ)*w + 1000*b ≤ 20000*L^6 := by linarith [one_le_pow₀ hL (n := 6)]
    rw [add_assoc]
    calc
      _ ≤ 1000000*(m+1:ℝ)*(3*L)^3 + 20000*L^6*(m+1:ℝ) :=
        add_le_add (by gcongr) (h1.trans (le_mul_of_one_le_right (by positivity) hm))
      _ = (27000000*L^3+20000*L^6)*(m+1:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ hL (n := 6)]) (by positivity)

theorem time_bound (hL : 200 ≤ L) (hE : 100000000*L^6 ≤ E)
    (hb : (Ram.bits N:ℝ) ≤ 3*L) (hw : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (hs : TrialParams.width N b d ≤ w) (hr : (Sampling.rounds N b A:ℝ) ≤ L^4)
    (hn : n ≤ (Sampling.rounds N b A+3)*((Nat.clog 2 N+3)^2*(m+2))) :
    ((((⌈E⌉₊ + (headerTime b w+4300)) * (8*(Ram.bits N+1)*(m+1)) +
      (1000000*(m+1)*Ram.bits N^3+1000*w+1000*b))+50*n:ℕ):ℝ) ≤ E*L^2*(m+1:ℝ) := by
  have hl : 1 ≤ L := by linarith
  have he : 1 ≤ E := by linarith [one_le_pow₀ hl (n := 6)]
  have hc : (⌈E⌉₊:ℝ) ≤ 2*E := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ E)]
  obtain ⟨hh,hx⟩ := raw_bound (m := m) hl hE hb hw hs
  have ht : ((⌈E⌉₊ + (headerTime b w+4300):ℕ):ℝ) ≤ 4*E := by
    rw [Nat.cast_add]; linarith [(Nat.cast_le (α := ℝ)).mpr hh]
  have hd : ((8*(Ram.bits N+1)*(m+1):ℕ):ℝ) ≤ 32*L*(m+1:ℝ) := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hp : 128*L+2 ≤ L^2 := by nlinarith
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  refine (add_le_add (add_le_add (mul_le_mul ht hd (by positivity) (by positivity)) hx)
    (sample_bound hl hE hb hr hn)).trans ?_
  calc
    _ = E*(128*L+2)*(m+1:ℝ) := by ring
    _ ≤ _ := by gcongr

theorem ready (h : ForestRound.Ready Q c D N b d (ℓ+2) w δ)
    (hr : ∀ A ≤ N^d, (scaledRounds N b A:ℝ) ≤ Real.log ((N:ℝ)+2)^4)
    (hL : 200 ≤ Real.log ((N:ℝ)+2))
    (hf : 100*Real.log ((N:ℝ)+2)^4 ≤ ((N:ℝ)+2)^(1:ℝ))
    (hg : 100000000*Real.log ((N:ℝ)+2)^(ℓ+8) ≤ ((N:ℝ)+2)^δ) :
    Ready Q c D N b d ℓ w δ := by
  let L := Real.log ((N:ℝ)+2)
  let E := ((N:ℝ)+2)^δ/L^(ℓ+2)
  change 200 ≤ L at hL
  have hL' : 1 ≤ L := by linarith
  have hE : 100000000*L^6 ≤ E := by
    unfold E
    rw [le_div_iff₀ (by positivity)]
    rw [mul_assoc,← pow_add,show 6+(ℓ+2)=ℓ+8 by omega]
    exact hg
  have hround (A) (hA : A ≤ N^d) : (Sampling.rounds N b A:ℝ) ≤ L^4 := by
    rw [Sampling.rounds,Nat.sub_add_cancel (ForestRound.scaled_positive h.allow.1 b A)]
    exact hr A hA
  refine ⟨h,?_,?_⟩
  · intro A hA
    rw [Real.rpow_one] at hf
    change 100*L^4 ≤ (N:ℝ)+2 at hf
    unfold Node.stride
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith [hround A hA,one_le_pow₀ hL' (n := 4)]
  intro m A n hA hn
  let t := (⌈E⌉₊ + (headerTime b w+4300)) * (8*(Ram.bits N+1)*(m+1)) +
    (1000000*(m+1)*Ram.bits N^3+1000*w+1000*b)
  refine ⟨t,?_,?_⟩
  · have hE' := ENNReal.ofReal_le_ofReal (Nat.le_ceil E)
    rw [ENNReal.ofReal_natCast] at hE'
    have he : Node.charge N b w (ℓ+2) δ+300 ≤ ((⌈E⌉₊ + (headerTime b w+4300):ℕ):ℝ≥0∞) := by
      rw [Node.charge,add_assoc]
      conv_rhs => rw [Nat.cast_add]
      refine add_le_add hE' ?_
      rw [show headerTime b w+4300=headerTime b w+4000+300 by omega]
      conv_rhs => rw [Nat.cast_add,Nat.cast_ofNat]
    unfold t
    conv_rhs => rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_left he _) le_rfl
  · have ht : ((t+50*n:ℕ):ℝ) ≤ E*L^2*(m+1:ℝ) :=
      time_bound hL hE (bits_log N hL') h.high h.setup (hround A hA) hn
    refine (mul_le_mul_of_nonneg_left ht (pow_nonneg (by linarith : 0 ≤ L) _)).trans_eq ?_
    calc
      _ = (m+1:ℝ)*(E*L^(ℓ+2)) := by ring
      _ = _ := by unfold E; rw [div_mul_cancel₀ _ (by positivity)]

theorem uniform (h : ForestRound.Uniform) : Uniform := by
  obtain ⟨Q,hQ,c,hc,hs⟩ := h
  refine ⟨Q,hQ,c,hc,fun b d => ?_⟩
  obtain ⟨D,hD⟩ := hs b d
  refine ⟨D,fun ℓ H hH δ hδ => ?_⟩
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hD (ℓ+2) H hH δ hδ,scaledRounds_eventually b d,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 200),
    polylog_le_rpow 100 4 one_pos,polylog_le_rpow 100000000 (ℓ+8) hδ] with N ha hr hl hf hg
  exact fun w hlo hhi => ready (ha w hlo hhi) hr hl hf hg

end GraphicMI.Ram.PackingBudget
