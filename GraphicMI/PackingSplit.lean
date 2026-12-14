module

public import GraphicMI.PackingMatroid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral prices for a packing

Use the expanded instance with a copy for each forest. Maximizing the
partition price separately over the copies of each label gives a single
integral price per label. The residual nonnegative forest price is no
larger than the forest price in any copy.
-/

@[expose] public section

namespace GraphicMI

variable {V E : Type*} [Fintype E] [DecidableEq E] {G : LGraph V E} {k : ℕ}

theorem LGraph.ForestCopies.mono {X Y : Finset (E × Fin k)}
    (h : G.ForestCopies k Y) (hxy : X ⊆ Y) : G.ForestCopies k X := by
  intro i
  apply (h i).mono
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy (Finset.mem_filter.mp he).2⟩

omit [Fintype E] [DecidableEq E] in
theorem ChoiceCopies.mono {X Y : Finset (E × Fin k)}
    (h : ChoiceCopies k Y) (hxy : X ⊆ Y) : ChoiceCopies k X :=
  Set.InjOn.mono (Finset.coe_subset.mpr hxy) h

namespace LGraph

theorem ForestCopies.packing {F : Finset (E × Fin k)}
    (h : G.ForestCopies k F) (hc : ChoiceCopies k F) : G.Packing k (F.image Prod.fst) := by
  refine ⟨fun i => Finset.univ.filter (fun e => (e, i) ∈ F), h, ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact hij (congrArg Prod.snd (hc (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 rfl))
  · ext e
    simp

theorem Packing.copies {I : Finset E} (h : G.Packing k I) :
    ∃ F : Finset (E × Fin k), G.ForestCopies k F ∧ ChoiceCopies k F ∧ F.image Prod.fst = I := by
  obtain ⟨b, hb, hd, rfl⟩ := h
  let F := Finset.univ.filter (fun x : E × Fin k => x.1 ∈ b x.2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i
    simpa [F] using hb i
  · rintro ⟨e, i⟩ hi ⟨e', j⟩ hj he
    change e = e' at he
    subst e'
    have : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hd hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact congrArg (Prod.mk e) this
  · ext e
    simp [F]

theorem packing_split (G : LGraph V E) (k : ℕ) (u : E → ℤ) (I : Finset E)
    (hI : G.Packing k I) (hmax : ∀ J, G.Packing k J → (∑ e ∈ J, u e) ≤ ∑ e ∈ I, u e) :
    ∃ u₀ u₁ : E → ℤ, (∀ e, 0 ≤ u₀ e) ∧ (∀ e, 0 ≤ u₁ e) ∧
      (∀ e, u e ≤ u₀ e + u₁ e) ∧ ∀ T, G.Forest T →
        (k : ℤ) * (∑ e ∈ T, u₀ e) + (∑ e, u₁ e) ≤ ∑ e ∈ I, u e := by
  by_cases hk : k = 0
  · subst k
    obtain rfl := packing_zero_iff.mp hI
    exact ⟨fun e => max 0 (u e), fun _ => 0, fun e => le_max_left _ _, fun _ => le_rfl,
      fun e => by simp, fun T _ => by simp⟩
  obtain ⟨F, _, hchoice, rfl⟩ := hI.copies
  have best (Y : Finset (E × Fin k)) (hy : G.ForestCopies k Y) (hc : ChoiceCopies k Y) :
      (∑ x ∈ Y, u x.1) ≤ ∑ x ∈ F, u x.1 := by
    have le := hmax _ (hy.packing hc)
    rwa [Finset.sum_image hc, Finset.sum_image hchoice] at le
  obtain ⟨p, q, hp, hq, hcost, hbound⟩ := nonnegative_split
    (fun _ _ h hf => hf.mono h) (fun _ _ h hc => hc.mono h)
    (G.copies_weightSplitting k) (fun x => u x.1) F best
  have pick (e : E) := Finset.univ.exists_max_image (fun i : Fin k => q (e, i))
    ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
  choose f _ hf using pick
  let b (e : E) := (e, f e)
  let u₁ (e : E) := q (b e)
  let u₀ (e : E) := max 0 (u e - u₁ e)
  refine ⟨u₀, u₁, fun _ => le_max_left _ _, fun _ => hq _, fun e => ?_, ?_⟩
  · exact sub_le_iff_le_add.mp (le_max_right _ _)
  intro T hT
  have hc : ChoiceCopies k (Finset.univ.image b) := by
    intro x hx y hy he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg b (show a = d from he)
  have ht : G.ForestCopies k (T ×ˢ Finset.univ) := by
    intro i
    simpa using hT
  have le := hbound _ _ ht hc
  rw [Finset.sum_image (show Function.Injective b from fun _ _ h => congrArg Prod.fst h).injOn,
    Finset.sum_product] at le
  rw [Finset.sum_image hchoice]
  apply le_trans _ le
  apply add_le_add_left
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  calc
    _ = ∑ _i : Fin k, u₀ e := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      max_le (hp (e, i)) (sub_le_iff_le_add.mpr
        ((hcost (e, i)).trans (add_le_add_right (hf e i (Finset.mem_univ _)) _)))

end LGraph

end GraphicMI
