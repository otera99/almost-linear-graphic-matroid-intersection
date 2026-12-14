module

public import GraphicMI.ExchangeBasic
public import GraphicMI.Update
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unit-capacity randomized update (Corollary 21)

All equations are per label. Empty classes and identity exchanges are allowed.
The input data consist of an injective output map fixing the selected tree
edges, and a tag for each label specifying its class.
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} [DecidableEq E] {K : ℕ} {F T C : Finset E} {f : E → E}

def edgeIndicator (S : Finset E) (x : E) : ℤ :=
  if x ∈ S then 1 else 0

/-- Equation (18). A selected tree edge is both removed and reinserted. -/
theorem indicator_exchanged (hsub : C.image f ⊆ T)
    (hid : ∀ e ∈ C, e ∈ T → f e = e) (x : E) :
    edgeIndicator (exchanged T C f) x =
      edgeIndicator T x + edgeIndicator C x - edgeIndicator (C.image f) x := by
  by_cases ht : x ∈ T
  · by_cases hc : x ∈ C
    · have hm : x ∈ C.image f := Finset.mem_image.mpr ⟨x, hc, hid x hc ht⟩
      simp [edgeIndicator, exchanged, hc, ht, hm]
    · by_cases hm : x ∈ C.image f <;> simp [edgeIndicator, exchanged, hc, ht, hm]
  · have hm : x ∉ C.image f := fun h => ht (hsub h)
    simp [edgeIndicator, exchanged, ht, hm]

private theorem sum_classes (F : Finset E) (tag : E → Fin K) (x : E) :
    (∑ j, edgeIndicator (exchangeClass F tag j) x) = edgeIndicator F x := by
  by_cases hx : x ∈ F <;> simp [edgeIndicator, hx]

private theorem sum_outputs (hinj : Set.InjOn f (F : Set E)) (tag : E → Fin K) (x : E) :
    (∑ j, edgeIndicator ((exchangeClass F tag j).image f) x) = edgeIndicator (F.image f) x := by
  by_cases hx : x ∈ F.image f
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have iff_mem (j : Fin K) : f e ∈ (exchangeClass F tag j).image f ↔ tag e = j := by
      constructor
      · intro h
        obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp h
        obtain ⟨hiF, hit⟩ := mem_exchangeClass.mp hi
        exact hinj hiF he hie ▸ hit
      · intro h
        exact Finset.mem_image_of_mem _ (mem_exchangeClass.mpr ⟨he, h⟩)
    simp [edgeIndicator, iff_mem, Finset.mem_image_of_mem f he]
  · have hn (j : Fin K) : x ∉ (exchangeClass F tag j).image f :=
      fun h => hx (Finset.image_subset_image (exchangeClass_subset _ _ _) h)
    simp [edgeIndicator, hx, hn]

/-- Equation (16). Each candidate is inserted in one class; injectivity
ensures that every occupied output is removed in exactly one class. -/
theorem sum_exchanged (hsub : F.image f ⊆ T)
    (hid : ∀ e ∈ F, e ∈ T → f e = e) (hinj : Set.InjOn f (F : Set E))
    (tag : E → Fin K) (x : E) :
    (∑ j, edgeIndicator (exchanged T (exchangeClass F tag j) f) x) =
      (K : ℤ) * edgeIndicator T x + edgeIndicator F x - edgeIndicator (F.image f) x := by
  have step (j : Fin K) := indicator_exchanged
    ((Finset.image_subset_image (f := f) (exchangeClass_subset F tag j)).trans hsub)
    (fun e he => hid e (exchangeClass_subset F tag j he)) x
  simp only [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_classes,
    sum_outputs hinj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact expected increment, including the output load needed for scaled routing. -/
theorem mean_exchanged (hK : 0 < K) (hsub : F.image f ⊆ T)
    (hid : ∀ e ∈ F, e ∈ T → f e = e) (hinj : Set.InjOn f (F : Set E))
    (tag : E → Fin K) (x : E) :
    mean (fun _ : Fin K => 1 / (K : ℝ))
      (fun j => edgeIndicator (exchanged T (exchangeClass F tag j) f) x) =
      (edgeIndicator T x : ℝ) +
        (1 / (K : ℝ)) * ((edgeIndicator F x : ℝ) - edgeIndicator (F.image f) x) := by
  have hk : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [mean, ← Finset.mul_sum, ← Int.cast_sum, sum_exchanged hsub hid hinj]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- Equation (17) for a single fixed routing and a uniform class draw. -/
theorem exchange_drift (hK : 0 < K) (hsub : F.image f ⊆ T)
    (hid : ∀ e ∈ F, e ∈ T → f e = e) (hinj : Set.InjOn f (F : Set E))
    (tag : E → Fin K) (x : E) :
    (1 - 1 / (K : ℝ)) * (edgeIndicator T x : ℝ) +
      (1 / (K : ℝ)) * (edgeIndicator F x : ℝ) ≤
      mean (fun _ : Fin K => 1 / (K : ℝ))
        (fun j => edgeIndicator (exchanged T (exchangeClass F tag j) f) x) := by
  rw [mean_exchanged hK hsub hid hinj]
  have hle : edgeIndicator (F.image f) x ≤ edgeIndicator T x := by
    by_cases h : x ∈ F.image f
    · simp [edgeIndicator, h, hsub h]
    · by_cases ht : x ∈ T <;> simp [edgeIndicator, h, ht]
  have hp : 0 ≤ 1 / (K : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  calc
    _ = (edgeIndicator T x : ℝ) +
          (1 / (K : ℝ)) * ((edgeIndicator F x : ℝ) - edgeIndicator T x) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Int.cast_le.mpr hle) _) hp) _

end GraphicMI
