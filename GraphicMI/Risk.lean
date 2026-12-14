module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Counting failures in a tree of adaptive calls with finite random tapes.
A fresh tape is required at each depth. Sibling calls may freely share it. -/

@[expose] public section
namespace GraphicMI

variable {Ω Γ Λ : Type*} [Fintype Ω] [Fintype Γ] [Fintype Λ]
  {M r s : ℕ} {P Q : Ω → Prop}

open Classical in
/-- The fraction of tapes satisfying P is at most r/M. -/
def Risk (M r : ℕ) (P : Ω → Prop) : Prop :=
  (Finset.univ.filter P).card * M ≤ r * Fintype.card Ω

namespace Risk

theorem iff_count [DecidablePred P] :
    Risk M r P ↔ (Finset.univ.filter P).card * M ≤ r * Fintype.card Ω := by
  have h : @Finset.filter Ω P (fun _ => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter P := by ext; simp
  unfold Risk
  rw [h]

theorem never (h : ∀ ω, ¬P ω) : Risk M r P := by
  classical
  simp [Risk,h]

theorem mono (h : Risk M r P) (he : ∀ ω, Q ω → P ω) : Risk M r Q := by
  classical
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card
    (Finset.monotone_filter_right _ (fun _ _ => he _)))).trans h

theorem add (hp : Risk M r P) (hq : Risk M s Q) : Risk M (r + s) (fun ω => P ω ∨ Q ω) := by
  classical
  apply iff_count.mpr
  unfold Risk at hp hq
  rw [Finset.filter_or, Nat.add_mul]
  refine (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add hp hq

theorem pull (e : Γ ≃ Ω) (hp : Risk M r P) : Risk M r (fun y => P (e y)) := by
  classical
  unfold Risk at *
  rw [Fintype.card_congr e, Finset.card_filter,
    Fintype.sum_equiv e _ (fun x => if P x then 1 else (0 : ℕ)) (fun _ => rfl)]
  rwa [Finset.card_filter] at hp

/-- A continuation may depend on the first result. Its guarantee is only
needed when the preceding call met its own specification. -/
theorem bind (hp : Risk M r P) {F : Ω → Γ → Prop}
    (hf : ∀ x, ¬ P x → Risk M s (F x)) :
    Risk M (r + s) (fun z : Ω × Γ => F z.1 z.2) := by
  classical
  have hi (x : Ω) : (Finset.univ.filter (F x)).card * M ≤
      (if P x then 1 else 0) * M * Fintype.card Γ + s * Fintype.card Γ := by
    by_cases hx : P x
    · simp only [hx, ite_true, one_mul]
      rw [Nat.mul_comm M]
      exact (Nat.mul_le_mul_right M (Finset.card_le_univ _)).trans (Nat.le_add_right _ _)
    · simpa [Risk,hx] using hf x hx
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hi x
  unfold Risk at hp ⊢
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.card_filter] at hs hp
  refine hs.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_id]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right (Fintype.card Γ) hp) _).trans_eq ?_
  ring

theorem fresh {n : ℕ} {F : (Fin (n+1) → Ω) → Prop} (hp : Risk M r P)
    (hf : ∀ x, ¬ P x → Risk M s (fun τ : Fin n → Ω => F (Fin.cons x τ))) :
    Risk M (r + s) F := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
  have h := bind hp hf
  have h' := pull e.symm h
  change Risk M (r+s) (fun τ => F (e (e.symm τ))) at h'
  simpa only [Equiv.apply_symm_apply] using h'

theorem project (e : Λ ≃ Ω × Γ) (hp : Risk M r P) :
    Risk M r (fun z => P (e z).1) := by
  have h : Risk M (r + 0) (fun z : Ω × Γ => P z.1) :=
    bind hp (F := fun x _ => P x) fun _ hx => never fun _ => hx
  exact pull e h

end Risk
end GraphicMI
