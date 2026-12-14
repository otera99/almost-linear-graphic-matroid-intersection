module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Int

/-!
# One-coordinate perturbation after isolation

Fix a unique optimum `I` for integer weights `w`. For each label `e`, we change
its weight by one in the direction favouring disagreement with `I`. This is
only for the analysis. The algorithm still maximizes the original weights.
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} [DecidableEq E]

/-- A unit bonus for including `e` if it is absent from `I`, or a unit penalty
for including it if it belongs to `I`. -/
def tilt (w : E → ℤ) (I : Finset E) (e x : E) : ℤ :=
  w x + if x = e then (if e ∈ I then -1 else 1) else 0

/-- Indicator of disagreement at one coordinate. -/
def mismatch (I F : Finset E) (e : E) : ℤ :=
  if (e ∈ F ↔ e ∈ I) then 0 else 1

theorem mismatch_nonneg (I F : Finset E) (e : E) : 0 ≤ mismatch I F e := by
  unfold mismatch
  split <;> decide

theorem mismatch_le_one (I F : Finset E) (e : E) : mismatch I F e ≤ 1 := by
  unfold mismatch
  split <;> decide

/-- Pointwise union bound before taking expectations. -/
theorem one_le_sum_mismatch [Fintype E] {I F : Finset E} (h : F ≠ I) :
    (1 : ℤ) ≤ ∑ e, mismatch I F e := by
  have hdiff : ¬ ∀ e, e ∈ F ↔ e ∈ I := fun he => h (Finset.ext he)
  obtain ⟨e, he⟩ := not_forall.mp hdiff
  have heq : mismatch I F e = 1 := by simp [mismatch, he]
  rw [← heq]
  exact Finset.single_le_sum (fun x _ => mismatch_nonneg I F x) (Finset.mem_univ e)

theorem sum_tilt (w : E → ℤ) (I F : Finset E) (e : E) :
    (∑ x ∈ F, tilt w I e x) =
      (∑ x ∈ F, w x) + if e ∈ F then (if e ∈ I then -1 else 1) else 0 := by
  simp only [tilt, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem sum_tilt_self_le (w : E → ℤ) (I : Finset E) (e : E) :
    (∑ x ∈ I, tilt w I e x) ≤ ∑ x ∈ I, w x := by
  rw [sum_tilt]
  by_cases h : e ∈ I <;> simp [h]

/-- The relative gain is exactly one for any set disagreeing at `e`. -/
theorem sum_tilt_sub_sum_tilt (w : E → ℤ) (I F : Finset E) (e : E) :
    (∑ x ∈ F, tilt w I e x) - (∑ x ∈ I, tilt w I e x) =
      (∑ x ∈ F, w x) - (∑ x ∈ I, w x) + mismatch I F e := by
  rw [sum_tilt, sum_tilt]
  by_cases hi : e ∈ I <;> by_cases hf : e ∈ F <;> simp [mismatch, hi, hf] <;> omega

variable {w : E → ℤ} {I F : Finset E}

/-- The unit perturbation may create ties but cannot dislodge the unique
integer optimum. For graphic intersection, `feasible` means a forest on both sides. -/
theorem tilt_optimal (e : E) {feasible : Finset E → Prop}
    (hopt : ∀ J, feasible J → J ≠ I → (∑ x ∈ J, w x) < ∑ x ∈ I, w x)
    (hF : feasible F) :
    (∑ x ∈ F, tilt w I e x) ≤ ∑ x ∈ I, tilt w I e x := by
  by_cases h : F = I
  · subst F
    exact le_rfl
  have hstrict := hopt F hF h
  have hunit := mismatch_le_one I F e
  have hgap := sum_tilt_sub_sum_tilt w I F e
  omega

/-- Any candidate reaching the optimum weight pays for its disagreement
with `I` at `e`, even when it is infeasible. -/
theorem tilt_candidate (e : E) (h : (∑ x ∈ I, w x) ≤ ∑ x ∈ F, w x) :
    (∑ x ∈ I, tilt w I e x) + mismatch I F e ≤ ∑ x ∈ F, tilt w I e x := by
  have := sum_tilt_sub_sum_tilt w I F e
  omega

end GraphicMI
