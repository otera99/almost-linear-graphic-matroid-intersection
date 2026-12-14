module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Int.Order.Basic

/-! Splitting an integral objective between two hereditary families. -/

@[expose] public section

namespace GraphicMI

variable {E : Type*}

/-- An integral price split with a common optimizer for the two objectives. -/
def WeightSplitting (P Q : Finset E → Prop) : Prop :=
  ∀ r : E → ℤ, ∃ (J : Finset E) (r₁ r₂ : E → ℤ),
    P J ∧ Q J ∧ (∀ e, r₁ e + r₂ e = r e) ∧
    (∀ S, P S → (∑ e ∈ S, r₁ e) ≤ ∑ e ∈ J, r₁ e) ∧
    (∀ S, Q S → (∑ e ∈ S, r₂ e) ≤ ∑ e ∈ J, r₂ e)

variable {P Q : Finset E → Prop}

/-- Deleting elements of negative weight preserves feasibility. -/
private theorem sum_max_zero_le
    (hP : ∀ ⦃S T : Finset E⦄, S ⊆ T → P T → P S)
    {w : E → ℤ} {J S : Finset E}
    (hopt : ∀ A, P A → (∑ e ∈ A, w e) ≤ ∑ e ∈ J, w e) (hS : P S) :
    (∑ e ∈ S, max 0 (w e)) ≤ ∑ e ∈ J, w e := by
  have h := hopt (S.filter fun e => 0 ≤ w e) (hP (Finset.filter_subset _ _) hS)
  simpa only [Finset.sum_filter, max_def] using h

/-- Truncating a price split at zero gives nonnegative weights that dominate
the objective pointwise. Their sum on any separately feasible pair is bounded
by the original objective at any common optimizer. -/
theorem nonnegative_split
    (hP : ∀ ⦃S T : Finset E⦄, S ⊆ T → P T → P S)
    (hQ : ∀ ⦃S T : Finset E⦄, S ⊆ T → Q T → Q S)
    (hsplit : WeightSplitting P Q) (r : E → ℤ) (I : Finset E)
    (hmax : ∀ S, P S → Q S → (∑ e ∈ S, r e) ≤ ∑ e ∈ I, r e) :
    ∃ u v : E → ℤ, (∀ e, 0 ≤ u e) ∧ (∀ e, 0 ≤ v e) ∧
      (∀ e, r e ≤ u e + v e) ∧
      ∀ S T, P S → Q T → (∑ e ∈ S, u e) + (∑ e ∈ T, v e) ≤ ∑ e ∈ I, r e := by
  obtain ⟨J, r₁, r₂, hPJ, hQJ, hr, h₁, h₂⟩ := hsplit r
  refine ⟨fun e => max 0 (r₁ e), fun e => max 0 (r₂ e),
    fun _ => le_max_left _ _, fun _ => le_max_left _ _, ?_, ?_⟩
  · intro e
    rw [← hr e]
    exact Int.add_le_add (le_max_right _ _) (le_max_right _ _)
  · intro S T hS hT
    calc
      _ ≤ (∑ e ∈ J, r₁ e) + (∑ e ∈ J, r₂ e) :=
        Int.add_le_add (sum_max_zero_le hP h₁ hS) (sum_max_zero_le hQ h₂ hT)
      _ = ∑ e ∈ J, r e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => hr e)
      _ ≤ _ := hmax J hPJ hQJ

end GraphicMI
