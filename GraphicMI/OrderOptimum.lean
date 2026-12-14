module

public import GraphicMI.PackingMatroid
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Order-preserving integerization of a matroid objective

An integer optimum saturates every positive prefix that is strictly
better than its complement. Otherwise augment its restriction to the
prefix, then extend back towards its original size. At most one element
is lost, and that element must lie outside the prefix.
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} [DecidableEq E]

/-- The two finite independence properties used by the greedy argument. -/
structure Augmentable (P : Finset E → Prop) : Prop where
  mono : ∀ ⦃I J⦄, I ⊆ J → P J → P I
  aug : ∀ ⦃I J : Finset E⦄, P I → P J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ P (insert e I)

theorem augmentable_matroid {P : Finset E → Prop} (M : Matroid E)
    (h : ∀ I : Finset E, M.Indep (I : Set E) ↔ P I) : Augmentable P := by
  constructor
  · intro I J hs hj
    exact (h I).mp (((h J).mpr hj).subset hs)
  · intro I J hi hj hlt
    obtain ⟨e, ⟨he, hne⟩, heI⟩ := ((h I).mpr hi).augment ((h J).mpr hj) (by simpa using hlt)
    exact ⟨e, he, hne, (h _).mp (by rw [Finset.coe_insert]; exact heI)⟩

theorem LGraph.packing_augmentable {V : Type*} (G : LGraph V E) (k : ℕ) :
    Augmentable (G.Packing k) :=
  augmentable_matroid (G.packingMatroid k) (G.packingMatroid_indep_iff k)

namespace Augmentable

variable {P : Finset E → Prop} (H : Augmentable P) {I S T : Finset E}

include H in
private theorem extend_to_size (hI : P I) (hS : P S) :
    ∃ W, I ⊆ W ∧ W ⊆ I ∪ S ∧ P W ∧ S.card ≤ W.card := by
  classical
  let candidates := (I ∪ S).powerset.filter fun W => I ⊆ W ∧ P W
  have hm (W : Finset E) : W ∈ candidates ↔ W ⊆ I ∪ S ∧ I ⊆ W ∧ P W := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨W, hw, hmax⟩ := candidates.exists_max_image Finset.card
    ⟨I, (hm _).mpr ⟨Finset.subset_union_left, Finset.Subset.refl _, hI⟩⟩
  obtain ⟨hs, hi, hp⟩ := (hm W).mp hw
  refine ⟨W, hi, hs, hp, Nat.le_of_not_lt ?_⟩
  intro hlt
  obtain ⟨x, hx, hne, hpx⟩ := H.aug hp hS hlt
  have h := hmax (insert x W) ((hm _).mpr ⟨Finset.insert_subset (Finset.mem_union_right _ hx) hs,
    hi.trans (Finset.subset_insert _ _), hpx⟩)
  rw [Finset.card_insert_of_notMem hne] at h
  omega

include H in
/-- Every integer optimum dominates every competitor on each strict
positive prefix. Neither distinct scores nor uniqueness are required. -/
theorem prefix_card (a : E → ℤ) (hS : P S)
    (ho : ∀ I, P I → (∑ e ∈ I, a e) ≤ ∑ e ∈ S, a e)
    (p : E → Prop) [DecidablePred p]
    (hp : ∀ x, p x → 0 < a x) (hgt : ∀ x y, p x → ¬p y → a y < a x)
    (hT : P T) (hsub : ∀ e ∈ T, p e) : T.card ≤ (S.filter p).card := by
  by_contra! hlt
  obtain ⟨x, hx, hn, hpx⟩ := H.aug (H.mono (Finset.filter_subset p S) hS) hT hlt
  have hxp := hsub x hx
  have hxS : x ∉ S := fun h => hn (Finset.mem_filter.mpr ⟨h, hxp⟩)
  obtain ⟨W, hW, hs, hw, hc⟩ := H.extend_to_size hpx hS
  have hxW : x ∈ W := hW (Finset.mem_insert_self _ _)
  have hu : W.erase x ⊆ S := by
    intro y hy
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
    rcases Finset.mem_union.mp (hs hm) with h | h
    · exact (Finset.mem_filter.mp ((Finset.mem_insert.mp h).resolve_left hne)).1
    · exact h
  have he := Finset.add_sum_erase W a hxW
  have hw' := ho W hw
  by_cases h : S ⊆ W.erase x
  · rw [Finset.Subset.antisymm hu h] at he
    have := hp x hxp
    omega
  obtain ⟨y, hy, hny⟩ := Finset.not_subset.mp h
  have hyx : y ≠ x := fun h => hxS (h ▸ hy)
  have hpy : ¬p y := fun h => hny (Finset.mem_erase.mpr
    ⟨hyx, hW (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, h⟩))⟩)
  have heq : insert y (W.erase x) = S := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hy hu)
    rw [Finset.card_insert_of_notMem hny, Finset.card_erase_of_mem hxW]
    omega
  have hsum := Finset.sum_insert (f := a) hny
  rw [heq] at hsum
  have := hgt x y hxp hpy
  omega

end Augmentable

/-- Match the largest remaining terms one pair at a time. If the sets
have equal cardinality, the values may have arbitrary signs. Otherwise
the extra elements on the right must be nonnegative. -/
theorem sum_le_of_prefix (w : E → ℝ) {S T : Finset E}
    (h : ∀ t ∈ T, (T.filter fun x => w t ≤ w x).card ≤ (S.filter fun x => w t ≤ w x).card)
    (hs : T.card = S.card ∨ ∀ x ∈ S, 0 ≤ w x) :
    (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    by_cases ht : T.Nonempty
    · obtain ⟨t, ht, hmax⟩ := T.exists_max_image w ht
      have hp : 0 < (T.filter fun x => w t ≤ w x).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, le_rfl⟩⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hp.trans_le (h t ht))
      obtain ⟨hxs, htx⟩ := Finset.mem_filter.mp hx
      obtain ⟨s, hmem, hmax'⟩ := S.exists_max_image w ⟨x, hxs⟩
      have hts : w t ≤ w s := htx.trans (hmax' x hxs)
      rw [← Finset.add_sum_erase T w ht, ← Finset.add_sum_erase S w hmem]
      refine add_le_add hts (ih (T.erase t) (Finset.erase_ssubset ht) ?_ ?_)
      · intro i hi
        have hiT := (Finset.mem_erase.mp hi).2
        have hit := hmax i hiT
        have his := hit.trans hts
        rw [Finset.filter_erase, Finset.filter_erase,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht, hit⟩),
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hmem, his⟩)]
        exact Nat.sub_le_sub_right (h i hiT) _
      · rcases hs with he | hnn
        · exact Or.inl (by rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hmem, he])
        · exact Or.inr fun i hi => hnn _ (Finset.mem_of_mem_erase hi)
    · have he := Finset.not_nonempty_iff_eq_empty.mp ht
      subst T
      rcases hs with heq | hnn
      · have he' : S = ∅ := Finset.card_eq_zero.mp heq.symm
        rw [he']
      · rw [Finset.sum_empty]
        exact Finset.sum_nonneg hnn

namespace Augmentable

variable {P : Finset E → Prop} (H : Augmentable P) {S T : Finset E}

include H in
/-- Strict inequalities between real values must remain strict in the
integer objective. Ties may be refined in any way. -/
theorem compare (a : E → ℤ) (w : E → ℝ)
    (hstrict : ∀ x y, 0 < a x → w y < w x → a y < a x)
    (hS : P S) (ho : ∀ I, P I → (∑ e ∈ I, a e) ≤ ∑ e ∈ S, a e)
    (hT : P T) (ht : ∀ t ∈ T, ∀ x, w t ≤ w x → 0 < a x)
    (hs : T.card = S.card ∨ ∀ x ∈ S, 0 ≤ w x) :
    (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e := by
  refine sum_le_of_prefix w ?_ hs
  intro t ht'
  exact H.prefix_card a hS ho (fun e => w t ≤ w e) (ht _ ht')
    (fun x y hx hy => hstrict _ _ (ht _ ht' _ hx) ((lt_of_not_ge hy).trans_le hx))
    (H.mono (Finset.filter_subset _ _) hT) (fun _ he => (Finset.mem_filter.mp he).2)

end Augmentable

end GraphicMI
