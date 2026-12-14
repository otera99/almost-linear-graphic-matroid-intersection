module

public import GraphicMI.PackingSplit
public import GraphicMI.ScaledAcceptance
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral split prices for the scaled rounds of §§7 and 9

Each packing price is first decomposed into a forest price and a
per-label price. In the two-choice case a label can carry only one
choice, so the larger of the two partition prices is charged once.
-/

@[expose] public section

namespace GraphicMI

variable {V W E : Type*} [Fintype E] [DecidableEq E]

private theorem packing_prices (G : LGraph V E) (k : ℕ) (u : E → ℤ) :
    ∃ (I : Finset E) (x z : E → ℤ), G.Packing k I ∧
      (∀ e, 0 ≤ x e) ∧ (∀ e, 0 ≤ z e) ∧ (∀ e, u e ≤ x e + z e) ∧
      ∀ T, G.Forest T → (k : ℤ) * (∑ e ∈ T, x e) + (∑ e, z e) ≤ ∑ e ∈ I, u e := by
  classical
  let candidates := Finset.univ.powerset.filter (G.Packing k)
  have mem (T : Finset E) : T ∈ candidates ↔ G.Packing k T := by simp [candidates]
  obtain ⟨I, hI, hmax⟩ := candidates.exists_max_image (fun T => ∑ e ∈ T, u e)
    ⟨∅, (mem _).mpr (G.packing_empty k)⟩
  obtain ⟨x, z, hx⟩ := G.packing_split k u I ((mem _).mp hI) (fun J h => hmax J ((mem _).mpr h))
  exact ⟨I, x, z, (mem _).mp hI, hx⟩

theorem LGraph.pair_prices (G : LGraph V E) (H : LGraph W E) (k₁ k₂ : ℕ)
    (u : E → ℤ) (I : Finset E)
    (hmax : ∀ J, G.Packing k₁ J → H.Packing k₂ J → (∑ e ∈ J, u e) ≤ ∑ e ∈ I, u e) :
    ∃ x y z : E → ℤ, (∀ e, 0 ≤ x e) ∧ (∀ e, 0 ≤ y e) ∧ (∀ e, 0 ≤ z e) ∧
      (∀ e, u e ≤ x e + y e + z e) ∧
      ∀ S T, G.Forest S → H.Forest T →
        (k₁ : ℤ) * (∑ e ∈ S, x e) + (k₂ : ℤ) * (∑ e ∈ T, y e) + (∑ e, z e) ≤
          ∑ e ∈ I, u e := by
  obtain ⟨p, q, _, _, hu, hbound⟩ := nonnegative_split
    (fun _ _ h hp => hp.mono h) (fun _ _ h hq => hq.mono h)
    (G.packing_weightSplitting H k₁ k₂) u I hmax
  obtain ⟨A, x, a, hA, hx, ha, hp, h₁⟩ := packing_prices G k₁ p
  obtain ⟨B, y, b, hB, hy, hb, hq, h₂⟩ := packing_prices H k₂ q
  refine ⟨x, y, fun e => a e + b e, hx, hy, fun e => add_nonneg (ha e) (hb e), ?_, ?_⟩
  · intro e
    have := (hu e).trans (add_le_add (hp e) (hq e))
    dsimp only
    omega
  · intro S T hS hT
    rw [Finset.sum_add_distrib]
    have := (add_le_add (h₁ S hS) (h₂ T hT)).trans (hbound A B hA hB)
    omega

namespace ScaledSplit

private theorem split_matroids (G : LGraph V E) (k₁ k₂ : ℕ) :
    WeightSplitting (fun F : Finset (E ⊕ E) => G.Packing k₁ F.toLeft ∧ G.Packing k₂ F.toRight)
      (fun F => Disjoint F.toLeft F.toRight) := by
  refine weightSplitting_of_matroids ((G.packingMatroid k₁).sum (G.packingMatroid k₂))
    (Cslib.unitPartitionMatroid (Sum.elim id id)) ?_ ?_
  · intro F
    rw [Matroid.sum_indep_iff, ← G.packingMatroid_indep_iff, ← G.packingMatroid_indep_iff]
    have hl : Sum.inl ⁻¹' (F : Set (E ⊕ E)) = (F.toLeft : Set E) := by ext; simp
    have hr : Sum.inr ⁻¹' (F : Set (E ⊕ E)) = (F.toRight : Set E) := by ext; simp
    rw [hl, hr]
  · intro F
    rw [Cslib.unitPartitionMatroid_indep_iff, Finset.disjoint_left]
    constructor
    · intro hinj e he hf
      exact Sum.inl_ne_inr (hinj (Finset.mem_toLeft.mp he) (Finset.mem_toRight.mp hf) rfl)
    · rintro hd (e | e) he (f | f) hf h
      · exact congrArg Sum.inl (show e = f from h)
      · change e = f at h
        subst f
        exact (hd (Finset.mem_toLeft.mpr he) (Finset.mem_toRight.mpr hf)).elim
      · change e = f at h
        subst f
        exact (hd (Finset.mem_toLeft.mpr hf) (Finset.mem_toRight.mpr he)).elim
      · exact congrArg Sum.inr (show e = f from h)

private theorem partition_price (q : E ⊕ E → ℤ) :
    ∃ C : Finset (E ⊕ E), Disjoint C.toLeft C.toRight ∧
      (∑ c ∈ C, q c) = ∑ e, max (q (.inl e)) (q (.inr e)) := by
  let A := Finset.univ.filter fun e => q (.inr e) ≤ q (.inl e)
  refine ⟨A.disjSum (Finset.univ \ A), by simp [Finset.disjoint_left], ?_⟩
  rw [Finset.sum_disjSum, ← Finset.sum_sdiff (Finset.subset_univ A)
    (f := fun e => max (q (.inl e)) (q (.inr e))), add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    exact (max_eq_right (le_of_not_ge (by simpa [A] using (Finset.mem_sdiff.mp he).2))).symm
  · exact Finset.sum_congr rfl fun e he => (max_eq_left (Finset.mem_filter.mp he).2).symm

theorem prices (G : LGraph V E) (k₁ k₂ : ℕ) (u : E ⊕ E → ℤ) (I : Finset (E ⊕ E))
    (hmax : ∀ J, Legal G k₁ k₂ J → (∑ e ∈ J, u e) ≤ ∑ e ∈ I, u e) :
    ∃ x y z : E → ℤ, (∀ e, 0 ≤ x e) ∧ (∀ e, 0 ≤ y e) ∧ (∀ e, 0 ≤ z e) ∧
      (∀ e, u (.inl e) ≤ x e + z e) ∧ (∀ e, u (.inr e) ≤ y e + z e) ∧
      ∀ S T, G.Forest S → G.Forest T →
        (k₁ : ℤ) * (∑ e ∈ S, x e) + (k₂ : ℤ) * (∑ e ∈ T, y e) + (∑ e, z e) ≤
          ∑ e ∈ I, u e := by
  obtain ⟨p, q, _, hq, hu, hbound⟩ := nonnegative_split
    (fun _ _ h hp => ⟨hp.1.mono (Finset.toLeft_subset_toLeft h),
      hp.2.mono (Finset.toRight_subset_toRight h)⟩)
    (fun _ _ h hd => hd.mono (Finset.toLeft_subset_toLeft h) (Finset.toRight_subset_toRight h))
    (split_matroids G k₁ k₂) u I (fun J hp hd => hmax J ⟨hd, hp⟩)
  obtain ⟨A, x, a, hA, hx, ha, hl, h₁⟩ := packing_prices G k₁ (fun e => p (.inl e))
  obtain ⟨B, y, b, hB, hy, hb, hr, h₂⟩ := packing_prices G k₂ (fun e => p (.inr e))
  obtain ⟨C, hc, heq⟩ := partition_price q
  refine ⟨x, y, fun e => a e + b e + max (q (.inl e)) (q (.inr e)), hx, hy, ?_, ?_, ?_, ?_⟩
  · exact fun e => add_nonneg (add_nonneg (ha e) (hb e)) ((hq _).trans (le_max_left _ _))
  · intro e
    have := hu (.inl e)
    have := hl e
    have := hb e
    dsimp only
    omega
  · intro e
    have := hu (.inr e)
    have := hr e
    have := ha e
    dsimp only
    omega
  · intro S T hS hT
    have hs := hbound (A.disjSum B) C (by simp [hA, hB]) hc
    rw [Finset.sum_disjSum, heq] at hs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := add_le_add (h₁ S hS) (h₂ T hT)
    omega

end ScaledSplit

end GraphicMI
