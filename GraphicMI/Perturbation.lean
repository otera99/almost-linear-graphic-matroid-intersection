module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-!
# Random isolation and preservation of strict comparisons (Lemma 10)

For each bad draw choose a coordinate where two optimizers disagree.
Erasing this coordinate loses no information about the draw, since the tie
determines its value. Overwriting it with an arbitrary symbol therefore
gives an injection from (bad draw, symbol) to (coordinate, draw).
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} {R : ℕ}

/-- Equation (11). A symbol in `Fin R` represents a random integer in [1, R]. -/
def perturb (a : E → ℤ) (N : ℕ) (ξ : E → Fin R) (e : E) : ℤ :=
  ((N * R : ℕ) + 1 : ℤ) * a e + ((ξ e).val + 1 : ℤ)

/-- The unique maximizer formulation used by `recovery`. -/
def Isolated (P : Finset E → Prop) (w : E → ℤ) : Prop :=
  ∃ I, P I ∧ ∀ J, P J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e

theorem sum_perturb (a : E → ℤ) (N : ℕ) (ξ : E → Fin R) (S : Finset E) :
    (∑ e ∈ S, perturb a N ξ e) =
      ((N * R : ℕ) + 1 : ℤ) * (∑ e ∈ S, a e) + ∑ e ∈ S, ((ξ e).val + 1 : ℤ) := by
  simp only [perturb, Finset.sum_add_distrib, Finset.mul_sum]

variable [Fintype E]

/-- The scaling in (11) preserves every strict comparison, including for
infeasible sets and signed integer profits. -/
theorem perturb_strict (a : E → ℤ) {N : ℕ} (hN : Fintype.card E ≤ N)
    (ξ : E → Fin R) {S T : Finset E} (h : (∑ e ∈ S, a e) < ∑ e ∈ T, a e) :
    (∑ e ∈ S, perturb a N ξ e) < ∑ e ∈ T, perturb a N ξ e := by
  have small : (∑ e ∈ S, ((ξ e).val + 1 : ℤ)) ≤ ((N * R : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _e ∈ S, (R : ℤ) := Finset.sum_le_sum fun e _ => by
        have := (ξ e).isLt
        omega
      _ = ((S.card * R : ℕ) : ℤ) := by simp
      _ ≤ _ := Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (S.card_le_univ.trans hN))
  have large : 0 ≤ ∑ e ∈ T, ((ξ e).val + 1 : ℤ) :=
    Finset.sum_nonneg fun _ _ => by omega
  have scaled := mul_le_mul_of_nonneg_left
    (show (∑ e ∈ S, a e) + 1 ≤ ∑ e ∈ T, a e by omega)
    (show (0 : ℤ) ≤ ((N * R : ℕ) + 1 : ℤ) by omega)
  rw [mul_add, mul_one] at scaled
  rw [sum_perturb, sum_perturb]
  omega

/-- No isolation hypothesis is needed to certify an accepted candidate. -/
theorem optimal_of_perturb (a : E → ℤ) {N : ℕ} (hN : Fintype.card E ≤ N)
    (ξ : E → Fin R) {S T : Finset E}
    (h : (∑ e ∈ S, perturb a N ξ e) ≤ ∑ e ∈ T, perturb a N ξ e) :
    (∑ e ∈ S, a e) ≤ ∑ e ∈ T, a e :=
  le_of_not_gt fun h' => (not_lt_of_ge h) (perturb_strict a hN ξ h')

variable [DecidableEq E]

/-- Random tapes for which the perturbed optimum is not unique. -/
noncomputable def badPerturbations (P : Finset E → Prop) (a : E → ℤ) (N R : ℕ) :
    Finset (E → Fin R) := by
  classical
  exact Finset.univ.filter fun ξ => ¬ Isolated P (perturb a N ξ)

@[simp] theorem mem_badPerturbations {P : Finset E → Prop} {a : E → ℤ}
    {N : ℕ} {ξ : E → Fin R} :
    ξ ∈ badPerturbations P a N R ↔ ¬ Isolated P (perturb a N ξ) := by
  classical
  simp [badPerturbations]

private def Opt (P : Finset E → Prop) (w : E → ℤ) (I : Finset E) : Prop :=
  P I ∧ ∀ J, P J → (∑ e ∈ J, w e) ≤ ∑ e ∈ I, w e

private def Tie (P : Finset E → Prop) (w : E → ℤ) (e : E) : Prop :=
  ∃ I J, Opt P w I ∧ Opt P w J ∧ e ∈ I ∧ e ∉ J

private theorem exists_tie {P : Finset E → Prop} {w : E → ℤ}
    (hP : ∃ I, P I) (hbad : ¬ Isolated P w) : ∃ e, Tie P w e := by
  classical
  let A := Finset.univ.filter P
  have mem (I) : I ∈ A ↔ P I := by simp [A]
  obtain ⟨S, hS⟩ := hP
  obtain ⟨I, hi, hmax⟩ := A.exists_max_image (fun J => ∑ e ∈ J, w e)
    ⟨S, (mem S).mpr hS⟩
  have hI : Opt P w I := ⟨(mem I).mp hi, fun J hJ => hmax J ((mem J).mpr hJ)⟩
  have hex : ∃ J, P J ∧ J ≠ I ∧ (∑ e ∈ I, w e) ≤ ∑ e ∈ J, w e := by
    by_contra hn
    exact hbad ⟨I, hI.1, fun J hJ hne => lt_of_not_ge fun h => hn ⟨J, hJ, hne, h⟩⟩
  obtain ⟨J, hj, hne, hle⟩ := hex
  have hJ : Opt P w J := ⟨hj, fun T hT => (hI.2 T hT).trans hle⟩
  have hdiff : ¬ ∀ e, e ∈ J ↔ e ∈ I := fun h => hne (Finset.ext h)
  obtain ⟨e, he⟩ := not_forall.mp hdiff
  by_cases h : e ∈ I
  · exact ⟨e, I, J, hI, hJ, h, fun hj' => he (iff_of_true hj' h)⟩
  · exact ⟨e, J, I, hJ, hI, Classical.byContradiction fun hj' => he (iff_of_false hj' h), h⟩

omit [Fintype E] in
private theorem tie_le {P : Finset E → Prop} {a : E → ℤ} {N : ℕ}
    {ξ η : E → Fin R} {e : E}
    (hξ : Tie P (perturb a N ξ) e) (hη : Tie P (perturb a N η) e)
    (h : ∀ x, x ≠ e → ξ x = η x) : ξ e ≤ η e := by
  obtain ⟨_, S, _, hs, _, heS⟩ := hξ
  obtain ⟨T, _, ht, _, heT, _⟩ := hη
  have same (x) (hx : x ≠ e) : perturb a N ξ x = perturb a N η x := by
    simp only [perturb, h x hx]
  have hS : (∑ x ∈ S, perturb a N ξ x) = ∑ x ∈ S, perturb a N η x :=
    Finset.sum_congr rfl fun x hx => same x (by rintro rfl; contradiction)
  have hT : (∑ x ∈ T.erase e, perturb a N ξ x) = ∑ x ∈ T.erase e, perturb a N η x :=
    Finset.sum_congr rfl fun x hx => same x (Finset.mem_erase.mp hx).1
  have h₁ := hs.2 T ht.1
  have h₂ := ht.2 S hs.1
  rw [hS, ← Finset.add_sum_erase T _ heT, hT] at h₁
  rw [← Finset.add_sum_erase T _ heT] at h₂
  simp only [perturb] at h₁ h₂
  omega

/-- Equation (13) in counting form. The proof works for every nonempty
feasible family. We do not need a rejection sampler or division by R. -/
theorem isolation_bound (P : Finset E → Prop) (hP : ∃ I, P I)
    (a : E → ℤ) (N R : ℕ) :
    (badPerturbations P a N R).card * R ≤ Fintype.card E * Fintype.card (E → Fin R) := by
  let B := badPerturbations P a N R
  have collect (ξ : B) : ∃ e, Tie P (perturb a N ξ.val) e :=
    exists_tie hP (mem_badPerturbations.mp ξ.property)
  let label (ξ : B) := Classical.choose (collect ξ)
  have tied (ξ : B) : Tie P (perturb a N ξ.val) (label ξ) := Classical.choose_spec (collect ξ)
  let enc : B × Fin R → E × (E → Fin R) :=
    fun ⟨ξ, r⟩ => (label ξ, fun x => if x = label ξ then r else ξ.val x)
  have inj : Function.Injective enc := by
    rintro ⟨ξ, r⟩ ⟨η, s⟩ heq
    obtain ⟨he, hw⟩ := Prod.mk.inj heq
    have hr : r = s := by simpa [← he] using congrFun hw (label ξ)
    have agree (x : E) (hx : x ≠ label ξ) : ξ.val x = η.val x := by
      simpa [← he, hx] using congrFun hw x
    have ht : Tie P (perturb a N η.val) (label ξ) := he.symm ▸ tied η
    have hξη : ξ = η := by
      apply Subtype.ext
      funext x
      by_cases hx : x = label ξ
      · subst x
        exact le_antisymm (tie_le (tied ξ) ht agree)
          (tie_le ht (tied ξ) fun y hy => (agree y hy).symm)
      · exact agree x hx
    exact Prod.ext hξη hr
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective enc inj

end GraphicMI
