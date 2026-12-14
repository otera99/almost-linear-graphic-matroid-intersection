module

public import GraphicMI.Spanning
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Rank in terms of connected components of a labelled graph

Compare a forest in a connected component with the auxiliary star
joining every vertex of the component to one fixed vertex. The two
edge sets have the same size by cut domination in both directions.
Neither the star nor its edge labels need to occur in the input graph.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} (G : LGraph V E) {J T : Finset E}

private def star (z : V) : LGraph V V := ⟨id, fun _ => z⟩

private theorem star_forest [DecidableEq V] (U : Finset V) (z : V) :
    (star z).Forest (U.erase z) := by
  intro x hx
  have hne := (Finset.mem_erase.mp hx).1
  exact ⟨fun y => decide (y = x), by simp [Cross, star, hne.symm],
    fun y _ hy => by simp [Cross, star, hy, hne.symm]⟩

/-- Any forest supported on U contains at most |U| - 1 edges. -/
theorem forest_card_on (U : Finset V) (hF : G.Forest T)
    (hU : ∀ e ∈ T, G.src e ∈ U ∧ G.dst e ∈ U) : T.card ≤ U.card - 1 := by
  classical
  by_cases ht : T.Nonempty
  · obtain ⟨i, hi⟩ := ht
    let z := G.src i
    have hz : z ∈ U := (hU i hi).1
    rw [← Finset.card_erase_of_mem hz]
    refine G.card_le_of_cuts hF (star z) (U.erase z) ?_
    intro c hc
    have heq (x : V) (hx : x ∈ U) : c x = c z := by
      by_cases he : x = z
      · rw [he]
      · exact not_not.mp (hc x (Finset.mem_erase.mpr ⟨he, hx⟩))
    intro e he hcross
    exact hcross ((heq _ (hU e he).1).trans (heq _ (hU e he).2).symm)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

variable [Fintype V]

open Classical in
noncomputable def part (J : Finset E) (z : V) : Finset V :=
  Finset.univ.filter (G.Joined J z)

@[simp] theorem mem_part {x z : V} : x ∈ G.part J z ↔ G.Joined J z x := by
  classical
  simp [part]

theorem part_eq {x y : V} (h : G.Joined J x y) : G.part J x = G.part J y := by
  ext z
  rw [mem_part, mem_part]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

theorem part_self (J : Finset E) (z : V) : z ∈ G.part J z :=
  G.mem_part.mpr (.refl _)

theorem part_mem_iff {x z : V} : x ∈ G.part J z ↔ G.part J x = G.part J z :=
  ⟨fun h => (G.part_eq (G.mem_part.mp h)).symm, fun h => h ▸ G.part_self J x⟩

theorem part_edge {z : V} {e : E} (he : e ∈ J) :
    G.src e ∈ G.part J z ↔ G.dst e ∈ G.part J z := by
  rw [part_mem_iff, part_mem_iff, G.part_eq (.edge e he)]

/-- In one component of J, a forest spanning J has exactly |U|-1 labels. -/
theorem part_card_of_spanning [DecidableEq V] (z : V) (ht : T ⊆ J) (hf : G.Forest T)
    (hs : ∀ e ∈ J, G.Spans T e) :
    (T.filter (fun e => G.part J (G.src e) = G.part J z)).card =
      (G.part J z).card - 1 := by
  let U := G.part J z
  let F := T.filter fun e => G.part J (G.src e) = U
  have hz : z ∈ U := G.part_self J z
  apply le_antisymm
  · apply G.forest_card_on _ (hf.mono (Finset.filter_subset _ _))
    intro e he
    obtain ⟨heT, hx⟩ := Finset.mem_filter.mp he
    have hm := G.part_mem_iff.mpr hx
    exact ⟨hm, (G.part_edge (ht heT)).mp hm⟩
  · change U.card - 1 ≤ F.card
    rw [← Finset.card_erase_of_mem hz]
    apply (star z).card_le_of_cuts (star_forest U z) G F
    intro c hc x hx hcx
    let d := fun v => if v ∈ U then c v else false
    have hT (e : E) (he : e ∈ T) : ¬G.Cross d e := by
      have hiff : G.src e ∈ U ↔ G.dst e ∈ U := G.part_edge (ht he)
      by_cases h : G.src e ∈ U
      · have heq : ¬G.Cross c e :=
          hc e (Finset.mem_filter.mpr ⟨he, G.part_mem_iff.mp h⟩)
        simpa only [Cross, d, ite_eq_left h, ite_eq_left (hiff.mp h)] using heq
      · simp [Cross, d, h, mt hiff.mpr h]
    have hxU := (Finset.mem_erase.mp hx).2
    have heq : d z = d x :=
      G.joined_iff.mp (G.mem_part.mp hxU) d (fun e he => hs e he d hT)
    change c x ≠ c z at hcx
    exact hcx (by simpa only [d, ite_eq_left hz, ite_eq_left hxU] using heq.symm)

variable [DecidableEq V]

noncomputable def parts (J : Finset E) := Finset.univ.image (G.part J)

theorem mem_parts (J : Finset E) (z : V) : G.part J z ∈ G.parts J :=
  Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩

theorem part_sum_labels (J T : Finset E) :
    T.card = ∑ U ∈ G.parts J, (T.filter (fun e => G.part J (G.src e) = U)).card :=
  Finset.card_eq_sum_card_fiberwise (fun e _ => G.mem_parts J (G.src e))

theorem rank_sum_parts (J : Finset E) :
    G.rank J = ∑ U ∈ G.parts J, (U.card - 1) := by
  have h0 : G.Forest ∅ := by simp [Forest]
  obtain ⟨T, _, hT, hf, hs⟩ := h0.extend_on (Finset.empty_subset J)
  rw [rank_eq_of_spanning_on hT hf hs, G.part_sum_labels J T]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hU
  exact G.part_card_of_spanning z hT hf hs

theorem rank_add_card_parts (J : Finset E) :
    G.rank J + (G.parts J).card = Fintype.card V := by
  have hc : (Finset.univ : Finset V).card = ∑ U ∈ G.parts J,
      (Finset.univ.filter (fun x => G.part J x = U)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => G.mem_parts J x)
  rw [Finset.card_univ] at hc
  have hones : (G.parts J).card = ∑ _ ∈ G.parts J, 1 := by simp
  rw [rank_sum_parts, hc, hones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hU
  have heq : (Finset.univ.filter (fun x => G.part J x = G.part J z)) = G.part J z := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, part_mem_iff]
  rw [heq]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨z, G.part_self J z⟩)

end GraphicMI.LGraph
