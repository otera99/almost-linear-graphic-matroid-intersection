module

public import GraphicMI.Ram.NodeCode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One slot for the input buffers, followed by three slots per round.
This budget holds also on branches with no surviving edges. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM ForestRound
open scoped ENNReal

def stride (N b A : ℕ) := 1+3*Sampling.rounds N b A

noncomputable def charge (N b w ℓ : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((N:ℝ)+2)^δ / Real.log ((N:ℝ)+2)^ℓ) + (headerTime b w+4000 : ℕ)

variable {Q : Program} {c D N b d ℓ w J j A k m : ℕ} {δ : ℝ} (h : Ready Q c D N b d ℓ w δ)

include h

theorem capacity (hJ : J ≤ (N+2)^4) : frontier N (exponent D) J < 2^w := by
  have hj := count_le h.allow.1 hJ (Nat.zero_le _)
  have hr := room_encoded h.word (by omega : J+2 ≤ (N+2)^6)
    (le_refl (frontier N (exponent D) J)) (Nat.zero_le _) (show 0 < 2^0 by decide)
  omega

theorem constant : 36 < 2^w := by
  have hb : 1 ≤ Ram.bits N := Nat.succ_pos _
  have hx : 6 ≤ w :=
    (show 6 ≤ 6+exponent D+1 by omega).trans
    ((Nat.le_mul_of_pos_right _ hb).trans h.word)
  exact lt_of_lt_of_le (by decide : 36 < 2^6) (Nat.pow_le_pow_right (by decide) hx)

theorem local_bounds (z : Place) (hA : A ≤ N^d) (he : z.env+4 < 2^w)
    (hm : m ≤ z.mp) (hp : z.mp ≤ N) (hx : z.x+Child.space z.mp < 2^w)
    (hu : k ≤ N) (hj : j+stride N b A ≤ (N+2)^4)
    (ho : z.out ≤ frontier N (exponent D) j) :
    Limits z k m N b A w ∧ z.finish m N b A+1 ≤ frontier N (exponent D) (j+1) := by
  have hp' := scaled_positive h.allow.1 b A
  have ht : Sampling.rounds N b A ≤ (N+2)^4 := by
    rw [Sampling.rounds,Nat.sub_add_cancel hp']
    exact (le_max_right _ _).trans (h.horizon A hA)
  have hN := h.allow.1
  have hl : 44*m+18 ≤ (N+2)^4 := by
    have hi : 64 ≤ (N+2)^3 := Nat.pow_le_pow_left (by omega : 4 ≤ N+2) 3
    rw [pow_succ]
    have := Nat.mul_le_mul_right (N+2) hi
    omega
  have hs : z.finish m N b A+1 ≤ z.out+2^(exponent D * Ram.bits N) := by
    have h₁ := Nat.mul_le_mul_left ((N+2)^4) (by omega : 2 ≤ N+2)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < N+2) (by unfold exponent; omega : 4+1 ≤ exponent D)
    rw [pow_succ] at h₂
    have := below N (exponent D)
    unfold Place.finish Place.base Place.hdr TrialSetup.splitSpace
    omega
  have hs' : z.finish m N b A+1 ≤ frontier N (exponent D) (j+1) := by
    have := advance ho (le_refl _)
    omega
  have hh := TrialParams.fits hN hA hu hu h.setup
  have hk := hh.double
  exact ⟨⟨constant h,he,hm,hx,hs'.trans_lt (capacity h (by unfold stride at hj; omega)),
    by omega,hh.long⟩,hs'⟩

omit h in
theorem charge_bound {t v : ℕ}
    (ht : Real.log ((N:ℝ)+2)^ℓ * (t:ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^δ)
    (hv : v ≤ t + (headerTime b w + 4000)*(m+1)) :
    (v:ℝ≥0∞) ≤ charge N b w ℓ δ * ((m+1:ℕ):ℝ≥0∞) := by
  have hp : 0 < Real.log ((N:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h' : (t:ℝ) ≤ (((N:ℝ)+2)^δ / Real.log ((N:ℝ)+2)^ℓ) * ((m+1:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    push_cast
    simpa only [mul_comm] using ht
  have he := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at he
  refine (Nat.cast_le.mpr hv).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,charge,add_mul]
  exact add_le_add he le_rfl

end GraphicMI.Ram.ScaledTrial.Node
