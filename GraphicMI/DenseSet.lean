module

public import GraphicMI.ComponentRank
public import GraphicMI.PreprocessBasic
public import GraphicMI.PackingMatroid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dense vertex certificates and the Nash-Williams criterion

A deficient rank inequality gives a dense *component* of the offending
edge set. The implication applies in particular to the edge set from a
deficient split cut, even if lower levels of the split have not run.
For the converse and the existence of tight rank certificates we use
the finite matroid union theorem.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} [Fintype E] [DecidableEq V]
  (G : LGraph V E) {U : Finset V} {J I : Finset E} {k : ℕ}

/-- All original labels with both endpoints in U. -/
def internal (U : Finset V) :=
  Finset.univ.filter (fun e => G.src e ∈ U ∧ G.dst e ∈ U)

@[simp] theorem mem_internal {e : E} :
    e ∈ G.internal U ↔ G.src e ∈ U ∧ G.dst e ∈ U := by
  simp [internal]

def Dense (k : ℕ) (U : Finset V) : Prop :=
  2 ≤ U.card ∧ k * (U.card - 1) < (G.internal U).card

theorem rank_internal_le (U : Finset V) : G.rank (G.internal U) ≤ U.card - 1 :=
  G.rank_le (fun _ hs hf => G.forest_card_on _ hf (fun _ he => G.mem_internal.mp (hs he)))

variable [Fintype V]

/-- Lemma 29(ii), at the level of the rank inequality. -/
theorem dense_part (hg : G.Loopless) (h : k * G.rank J < J.card) :
    ∃ U ∈ G.parts J, G.Dense k U := by
  by_contra hno
  apply h.not_ge
  rw [G.part_sum_labels J J, rank_sum_parts, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hU
  have hsub : (J.filter fun e => G.part J (G.src e) = G.part J z) ⊆ G.internal (G.part J z) := by
    intro e he
    obtain ⟨heJ, hez⟩ := Finset.mem_filter.mp he
    have hm := G.part_mem_iff.mpr hez
    exact G.mem_internal.mpr ⟨hm, (G.part_edge heJ).mp hm⟩
  refine (Finset.card_le_card hsub).trans (Nat.le_of_not_lt ?_)
  intro hlt
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  obtain ⟨hx, hy⟩ := G.mem_internal.mp he
  exact hno ⟨_, G.mem_parts J z, Finset.one_lt_card.mpr ⟨_, hx, _, hy, hg e⟩, hlt⟩

variable [DecidableEq E]

omit [Fintype V] in
theorem Dense.obstruction {G : LGraph V E} (h : G.Dense k U) :
    ¬G.Packing k Finset.univ := by
  intro hp
  have hle := hp.card_le_rank (G.internal U) (Finset.subset_univ _)
  rw [Nat.mul_comm] at hle
  exact h.2.not_ge (hle.trans (Nat.mul_le_mul_left _ (G.rank_internal_le U)))

/-- The finite Nash-Williams criterion, with no connectivity assumption. -/
theorem packing_all_iff (hg : G.Loopless) (k : ℕ) :
    G.Packing k Finset.univ ↔ ∀ U, ¬G.Dense k U := by
  refine ⟨fun hp _ hd => hd.obstruction hp, ?_⟩
  intro h
  rw [packing_iff_rank]
  intro J _
  apply Nat.le_of_not_lt
  intro hj
  obtain ⟨U, _, hu⟩ := G.dense_part hg hj
  exact h U hu

omit [Fintype V] [DecidableEq V] in
/-- Every maximum packing has the cardinality certified by a rank witness,
as in (21). This proof gives existence via matroid union. -/
theorem packing_certificate (hp : G.Packing k I)
    (hmax : ∀ F, G.Packing k F → F.card ≤ I.card) :
    ∃ J, I.card = Fintype.card E - J.card + k * G.rank J := by
  obtain ⟨F, J, _, _, hf, hopt, he⟩ := G.packing_minmax k Finset.univ
  refine ⟨J, ?_⟩
  rw [le_antisymm (hopt _ (Finset.subset_univ _) hp) (hmax F hf), he,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

omit [DecidableEq E] in
/-- A deficient upper bound alone suffices (Remark 30). -/
theorem dense_of_deficiency (hg : G.Loopless) {h : ℕ}
    (hc : Fintype.card E - J.card + k * G.rank J ≤ h) (hh : h < Fintype.card E) :
    ∃ U ∈ G.parts J, G.Dense k U :=
  G.dense_part hg (by omega)

theorem dense_of_packing (hg : G.Loopless) (hp : G.Packing k I)
    (hmax : ∀ F, G.Packing k F → F.card ≤ I.card) (hh : I.card < Fintype.card E) :
    ∃ U, G.Dense k U := by
  obtain ⟨J, hc⟩ := G.packing_certificate hp hmax
  obtain ⟨U, _, hu⟩ := G.dense_of_deficiency hg hc.ge hh
  exact ⟨U, hu⟩

end GraphicMI.LGraph
