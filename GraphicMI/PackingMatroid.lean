module

public import GraphicMI.GraphMatroid
public import GraphicMI.Cslib.Union
public import GraphicMI.ScaledPacking
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Matroid union and the expanded set of copies

The common ground set in Corollary 4 is the original label set. The
auxiliary price split in §§7 and 9 instead uses a copy of each label
for each forest, with a partition constraint on copies of a label.
-/

@[expose] public section

namespace GraphicMI

variable {V W E : Type*}

def ChoiceCopies (k : ℕ) (F : Finset (E × Fin k)) :=
  Set.InjOn Prod.fst (F : Set (E × Fin k))

namespace LGraph

variable [DecidableEq E] (G : LGraph V E) (H : LGraph W E)

noncomputable def packingMatroid (k : ℕ) : Matroid E :=
  Cslib.matroidUnion fun _ : Fin k => G.matroid

theorem unionIndep_iff_packing (k : ℕ) (F : Finset E) :
    Cslib.IsUnionIndep (fun _ : Fin k => G.matroid) (F : Set E) ↔ G.Packing k F := by
  constructor
  · intro h
    obtain ⟨b, hb, hd, hu⟩ := Cslib.exists_partition_of_isUnionIndep h
    exact ⟨b, fun i => (G.matroid_indep_iff _).mp (hb i), hd, hu⟩
  · rintro ⟨b, hb, _, rfl⟩
    refine ⟨fun i => (b i : Set E), fun i => (G.matroid_indep_iff _).mpr (hb i), ?_⟩
    ext e
    simp

@[simp] theorem packingMatroid_indep_iff (k : ℕ) (F : Finset E) :
    (G.packingMatroid k).Indep (F : Set E) ↔ G.Packing k F :=
  (Cslib.matroidUnion_indep_iff_of_finite _ F.finite_toSet).trans
    (G.unionIndep_iff_packing k F)

theorem packing_iff_rank (k : ℕ) (F : Finset E) :
    G.Packing k F ↔ ∀ J ⊆ F, J.card ≤ k * G.rank J := by
  have h := Cslib.exists_partition_indep_const_iff G.matroid k F
  simp only [matroid_indep_iff, matroid_eRk, ← Nat.cast_mul, Nat.cast_le] at h
  exact h

/-- A tight rank certificate for maximum-cardinality forest packing. -/
theorem packing_minmax (k : ℕ) (S : Finset E) :
    ∃ I J : Finset E, I ⊆ S ∧ J ⊆ S ∧ G.Packing k I ∧
      (∀ T ⊆ S, G.Packing k T → T.card ≤ I.card) ∧
      I.card = (S \ J).card + k * G.rank J := by
  obtain ⟨I, J, hI, hJ, hi, he⟩ :=
    Cslib.exists_isUnionIndep_card_eq (fun _ : Fin k => G.matroid) S
  simp only [matroid_eRk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj] at he
  refine ⟨I, J, hI, hJ, (G.unionIndep_iff_packing k I).mp hi, ?_, he⟩
  exact fun _ hTS hT => (hT.card_le_certificate hTS J).trans_eq he.symm

theorem packing_weightSplitting [Finite E] (k l : ℕ) :
    WeightSplitting (G.Packing k) (H.Packing l) :=
  weightSplitting_of_matroids (G.packingMatroid k) (H.packingMatroid l)
    (G.packingMatroid_indep_iff k) (H.packingMatroid_indep_iff l)

variable [Fintype E]

def ForestCopies (k : ℕ) (F : Finset (E × Fin k)) :=
  ∀ i : Fin k, G.Forest (Finset.univ.filter (fun e => (e, i) ∈ F))

def copiesMatroid (k : ℕ) : Matroid (E × Fin k) :=
  (Matroid.sum' (fun _ : Fin k => G.matroid)).comap Prod.swap

@[simp] theorem copiesMatroid_indep_iff (k : ℕ) (F : Finset (E × Fin k)) :
    (G.copiesMatroid k).Indep (F : Set (E × Fin k)) ↔ G.ForestCopies k F := by
  have inj : Function.Injective (Prod.swap : E × Fin k → Fin k × E) :=
    (Equiv.prodComm E (Fin k)).injective
  rw [copiesMatroid, Matroid.comap_indep_iff, and_iff_left inj.injOn, Matroid.sum'_indep_iff]
  apply forall_congr'
  intro i
  rw [← G.matroid_indep_iff]
  have heq : Prod.mk i ⁻¹' (Prod.swap '' (F : Set (E × Fin k))) =
      (Finset.univ.filter (fun e => (e, i) ∈ F) : Set E) := by
    ext e
    simp
  rw [heq]

theorem copies_weightSplitting (k : ℕ) :
    WeightSplitting (G.ForestCopies k) (ChoiceCopies (E := E) k) :=
  weightSplitting_of_matroids (G.copiesMatroid k) (Cslib.unitPartitionMatroid Prod.fst)
    (G.copiesMatroid_indep_iff k) (fun _ => Cslib.unitPartitionMatroid_indep_iff)

end LGraph

end GraphicMI
