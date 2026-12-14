module

public import GraphicMI.Graph
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Disjoint forest packings

The blocks may be empty. Using `Fin k` indices also allows the zero budget
without requiring a default color. For a positive budget the same packing
can be represented by a function assigning a color to every label.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} [DecidableEq E] {G : LGraph V E} {F J : Finset E} {k u v : ℕ}

def Packing (G : LGraph V E) (k : ℕ) (F : Finset E) : Prop :=
  ∃ blocks : Fin k → Finset E, (∀ i, G.Forest (blocks i)) ∧
    Pairwise (fun i j => Disjoint (blocks i) (blocks j)) ∧
    Finset.univ.biUnion blocks = F

theorem packing_empty (G : LGraph V E) (k : ℕ) : G.Packing k ∅ := by
  exact ⟨fun _ => ∅, fun _ _ he => (Finset.notMem_empty _ he).elim,
    fun _ _ _ => disjoint_bot_left, by ext e; simp⟩

theorem packing_zero_iff : G.Packing 0 F ↔ F = ∅ := by
  constructor
  · rintro ⟨b, _, _, rfl⟩
    simp
  · rintro rfl
    exact G.packing_empty 0

theorem Packing.mono (h : G.Packing k F) (hJ : J ⊆ F) : G.Packing k J := by
  obtain ⟨b, hf, hd, rfl⟩ := h
  refine ⟨fun i => J ∩ b i, fun i => (hf i).mono Finset.inter_subset_right,
    fun i j hij => (hd hij).mono Finset.inter_subset_right Finset.inter_subset_right, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp hi).1
  · intro he
    obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp (hJ he)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨he, hb⟩⟩

theorem Packing.of_color (color : E → Fin k)
    (hf : ∀ i, G.Forest (F.filter fun e => color e = i)) : G.Packing k F := by
  refine ⟨_, hf, ?_, ?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  · ext e
    simp

theorem packing_iff_color (hk : 0 < k) :
    G.Packing k F ↔ ∃ color : E → Fin k, ∀ i, G.Forest (F.filter fun e => color e = i) := by
  constructor
  · rintro ⟨b, hf, _, rfl⟩
    have h : ∀ e : E, ∃ i, e ∈ Finset.univ.biUnion b → e ∈ b i := by
      intro e
      by_cases he : e ∈ Finset.univ.biUnion b
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
        exact ⟨i, fun _ => hi⟩
      · exact ⟨⟨0, hk⟩, fun h => (he h).elim⟩
    choose color hc using h
    refine ⟨color, fun i => (hf i).mono ?_⟩
    intro e he
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp he
    exact hc e hm
  · rintro ⟨color, hf⟩
    exact Packing.of_color color hf

theorem packing_one_iff : G.Packing 1 F ↔ G.Forest F := by
  rw [packing_iff_color (by decide : 0 < 1)]
  constructor
  · rintro ⟨color, hf⟩
    exact (hf 0).mono fun _ he => Finset.mem_filter.mpr ⟨he, Subsingleton.elim _ _⟩
  · intro hf
    exact ⟨fun _ => 0, fun _ => hf.mono (Finset.filter_subset _ _)⟩

omit [DecidableEq E] in
theorem rank_mono (G : LGraph V E) (h : F ⊆ J) : G.rank F ≤ G.rank J :=
  Finset.sup_mono (Finset.powerset_mono.mpr h)

/-- Upper bound for the number of packed edges in an arbitrary test set J. -/
theorem Packing.card_le_rank (h : G.Packing k F) (J : Finset E) (hJ : J ⊆ F) :
    J.card ≤ G.rank J * k := by
  obtain ⟨b, hf, _, hcover⟩ := h.mono hJ
  have hb (i : Fin k) (_ : i ∈ Finset.univ) : (b i).card ≤ G.rank J := by
    rw [← G.rank_forest (hf i)]
    have hs : b i ⊆ J :=
      hcover ▸ Finset.subset_biUnion_of_mem b (Finset.mem_univ i)
    exact G.rank_mono hs
  have hle := Finset.card_biUnion_le_card_mul _ _ _ hb
  simpa [hcover, Nat.mul_comm] using hle

/-- Any test set gives a certificate upper bound for packing on S. -/
theorem Packing.card_le_certificate {S : Finset E} (h : G.Packing k F) (hs : F ⊆ S)
    (J : Finset E) : F.card ≤ (S \ J).card + k * G.rank J := by
  have hsub : G.rank (F ∩ J) ≤ G.rank J := G.rank_mono Finset.inter_subset_right
  rw [← Finset.card_sdiff_add_card_inter F J, Nat.mul_comm k]
  exact Nat.add_le_add
    (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl J)))
    ((h.card_le_rank _ Finset.inter_subset_left).trans (Nat.mul_le_mul_right _ hsub))

private theorem union_split (b : Fin (u + v) → Finset E) :
    Finset.univ.biUnion b =
      Finset.univ.biUnion (fun i : Fin u => b (finSumFinEquiv (.inl i))) ∪
      Finset.univ.biUnion (fun j : Fin v => b (finSumFinEquiv (.inr j))) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact .inl ⟨i, hi⟩
    · exact .inr ⟨j, hi⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨_, hi⟩
    · exact ⟨_, hj⟩

/-- Splitting the color budget as in §7 is exact, including zero budgets. -/
theorem packing_add_iff :
    G.Packing (u + v) F ↔
      ∃ A B, Disjoint A B ∧ A ∪ B = F ∧ G.Packing u A ∧ G.Packing v B := by
  constructor
  · rintro ⟨b, hf, hd, rfl⟩
    refine ⟨_, _, ?_, (union_split b).symm, ⟨_, fun _ => hf _, ?_, rfl⟩,
      ⟨_, fun _ => hf _, ?_, rfl⟩⟩
    · rw [Finset.disjoint_biUnion_left]
      intro i _
      rw [Finset.disjoint_biUnion_right]
      intro j _
      exact hd (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
    · exact fun _ _ hij => hd (fun h => hij (Sum.inl_injective (finSumFinEquiv.injective h)))
    · exact fun _ _ hij => hd (fun h => hij (Sum.inr_injective (finSumFinEquiv.injective h)))
  · rintro ⟨A, B, hd, rfl, ⟨a, ha, da, rfl⟩, ⟨b, hb, db, rfl⟩⟩
    let c : Fin (u + v) → Finset E := Sum.elim a b ∘ finSumFinEquiv.symm
    have hab (i : Fin u) (j : Fin v) : Disjoint (a i) (b j) :=
      hd.mono (Finset.subset_biUnion_of_mem a (Finset.mem_univ i))
        (Finset.subset_biUnion_of_mem b (Finset.mem_univ j))
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i
      change G.Forest (Sum.elim a b (finSumFinEquiv.symm i))
      cases finSumFinEquiv.symm i with
      | inl i => exact ha i
      | inr j => exact hb j
    · intro i j hij
      have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
        fun h => hij (finSumFinEquiv.symm.injective h)
      simp only [c, Function.comp_apply]
      generalize finSumFinEquiv.symm i = x, finSumFinEquiv.symm j = y at *
      rcases x with i | i <;> rcases y with j | j
      · exact da (fun h => hne (congrArg Sum.inl h))
      · exact hab i j
      · exact (hab j i).symm
      · exact db (fun h => hne (congrArg Sum.inr h))
    · rw [union_split c]
      simp only [c, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

end GraphicMI.LGraph
