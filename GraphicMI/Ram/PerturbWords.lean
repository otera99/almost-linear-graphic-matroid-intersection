module

public import GraphicMI.PerturbationBudget
import Mathlib.Tactic.Linarith

/-!
# Signed words for the negated perturbed profit

A signed word is a sign bit followed by an unsigned magnitude. The
optional inversion first converts minimization costs to profits. Zero
must receive a positive perturbation in both modes.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb

def sign (z : ℤ) : ℕ := if z < 0 then 1 else 0

def score (flip : Bool) (z : ℤ) := if flip then -z else z

def price (N R : ℕ) (z : ℤ) (u : Fin R) :=
  -(((N*R:ℕ)+1 : ℤ) * z + (u.val + 1 : ℤ))

def bit (flip : Bool) (s x : ℕ) :=
  (if s = flip.toNat then 1 else 0) + (if x = 0 then 1 else 0) * flip.toNat

def bound (N R A : ℕ) := (N*R+1)*A + R

variable {N R A w : ℕ} (flip : Bool) (z : ℤ) (u : Fin R)

theorem bit_eq :
    bit flip (sign z) z.natAbs = if 0 ≤ score flip z then 1 else 0 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · cases flip <;> simp [bit,sign,score,h,h.not_ge,h.ne,h.le]
  · cases flip <;> rfl
  · cases flip <;> simp [bit,sign,score,h.not_gt,h.not_ge,h.le,h.ne']

theorem words (hN : 0 < N) :
    let s := bit flip (sign z) z.natAbs
    let t := u.val+1
    let x := (N*R+1)*z.natAbs
    let y := price N R (score flip z) u
    s = sign y ∧ x + s*t - (1-s)*t = y.natAbs := by
  rw [bit_eq]
  let a := score flip z
  have ha : z.natAbs = a.natAbs := by simp [a,score]; split <;> simp
  let r := N*R+1
  let t := u.val+1
  have he : price N R a u = -((r:ℤ)*a + (t:ℤ)) := by simp [price,r,t]
  have ht : t < r := Nat.succ_lt_succ (u.isLt.trans_le (Nat.le_mul_of_pos_left _ hN))
  have ht' : 0 < t := Nat.succ_pos _
  rw [ha,he]
  change (let s := if 0 ≤ a then 1 else 0
          s = sign (-((r:ℤ)*a + (t:ℤ))) ∧ r*a.natAbs + s*t - (1-s)*t =
            (-((r:ℤ)*a + (t:ℤ))).natAbs)
  by_cases h : 0 ≤ a
  · have hv : (r * a.natAbs : ℕ) = (r:ℤ)*a := by
      rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_nonneg h]
    simp only [h,ite_true,sign,one_mul,Nat.sub_self,zero_mul,Nat.sub_zero]
    split <;> omega
  · have hv : (r * a.natAbs : ℕ) = -((r:ℤ)*a) := by
      rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_neg (by omega),mul_neg]
    have hx := Nat.le_mul_of_pos_right r (show 0 < a.natAbs by omega)
    simp only [h,ite_false,sign,zero_mul,Nat.add_zero,Nat.sub_zero,one_mul]
    split <;> omega

theorem price_bound (ha : z.natAbs ≤ A) :
    (price N R (score flip z) u).natAbs ≤ bound N R A := by
  unfold bound price
  rw [Int.natAbs_neg]
  refine (Int.natAbs_add_le _ _).trans ?_
  have hz : (score flip z).natAbs = z.natAbs := by unfold score; split <;> simp
  rw [Int.natAbs_mul,hz]
  exact Nat.add_le_add (by
    rw [show ((N*R:ℕ)+1:ℤ).natAbs = N*R+1 by omega]
    exact Nat.mul_le_mul_left _ ha) (by have := u.isLt; omega)

theorem fits (hN : 0 < N) (ha : z.natAbs ≤ A) (hw : bound N R A < 2^w) :
    let s := bit flip (sign z) z.natAbs
    let t := u.val+1
    let x := (N*R+1)*z.natAbs
    s ≤ 1 ∧ t < 2^w ∧ x < 2^w ∧ s*t < 2^w ∧ (1-s)*t < 2^w ∧ x+s*t < 2^w := by
  have hs := (words flip z u hN).1
  have hx := Nat.mul_le_mul_left (N*R+1) ha
  unfold bound at hw
  dsimp only
  have hv := u.isLt
  have hb : bit flip (sign z) z.natAbs ≤ 1 := by rw [hs,sign]; split <;> decide
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> rw [h] <;> simp <;> omega

/-- One host width works for every possible draw and every restricted
or duplicated set of labels. -/
def width (N b d : ℕ) := (b+d+8)*(Nat.log 2 N+1)

theorem width_fits {b d : ℕ} (hN : 2 ≤ N) (ha : A ≤ N^d) :
    let R := perturbRange N b
    1 < 2^width N b d ∧ N*R+1 < 2^width N b d ∧
      bound N R A < 2^width N b d := by
  let R := perturbRange N b
  have hr : R ≤ N ^ (b+3) := by
    rw [show b+3=2+(b+1) by omega,pow_add]
    exact (perturbRange_upper (by omega : 0 < N) b).le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 2))
  have hu : max A 1 ≤ N^d := max_le ha (Nat.pow_pos (by omega))
  have hv := profit_power hN le_rfl hr hu
  have he : N^(b+d+8) < 2^width N b d := by
    unfold width
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N) (by omega)
  have hb := hv.trans_lt he
  unfold profitBudget at hb
  have hc := Nat.le_mul_of_pos_left ((N*R+1)*max A 1+R) (show 0 < N by omega)
  have hd := Nat.le_mul_of_pos_right (N*R+1) (show 0 < max A 1 by omega)
  have hf := Nat.mul_le_mul_left (N*R+1) (le_max_left A 1)
  dsimp only [bound]
  unfold R at *
  omega

end GraphicMI.Ram.Perturb
