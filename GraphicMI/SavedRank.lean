module

public import GraphicMI.DenseSet
public import GraphicMI.Arboricity

/-!
# Rank witnesses on nested restrictions

A saved split cut first gives an upper bound for the relaxed solution.
The rank test set survives lifting from the edge subtype of a request.
When the children certify feasibility the bound becomes tight.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E D : Type*} {G : LGraph V E} {k n : ℕ}

theorem rank_restrict (G : LGraph V E) (f : D ↪ E) (J : Finset D) :
    (G.restrict f).rank J = G.rank (J.map f) := by
  classical
  apply le_antisymm
  · refine (G.restrict f).rank_le fun I hi hf => ?_
    have hle := G.rank_mono ((Finset.map_subset_map (f := f)).mpr hi)
    rwa [G.rank_forest ((G.forest_restrict f I).mp hf), Finset.card_map] at hle
  · refine G.rank_le fun I hi hf => ?_
    let S := J.filter fun i => f i ∈ I
    have he : S.map f = I := by
      ext e
      constructor
      · intro h
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hiS).2
      · intro h
        obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp (hi h)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi', h⟩, rfl⟩
    have hS : (G.restrict f).Forest S := (G.forest_restrict f S).mpr (he.symm ▸ hf)
    have hle := (G.restrict f).rank_mono (show S ⊆ J from Finset.filter_subset _ _)
    rw [(G.restrict f).rank_forest hS] at hle
    rwa [← he, Finset.card_map]

variable [Fintype E]

structure SavedRank (G : LGraph V E) (k n : ℕ) where
  test : Finset E
  bound : Fintype.card E - test.card + k * G.rank test ≤ n

namespace SavedRank

def change {l m : ℕ} (W : G.SavedRank k n) (hk : k = l) (hn : n = m) :
    G.SavedRank l m := ⟨W.test, by rw [← hk, ← hn]; exact W.bound⟩

def map [Fintype D] (f : D ↪ E) (he : Fintype.card D = Fintype.card E)
    (W : (G.restrict f).SavedRank k n) : G.SavedRank k n :=
  ⟨W.test.map f, by rw [Finset.card_map, ← rank_restrict, ← he]; exact W.bound⟩

theorem tight [DecidableEq E] {I : Finset E} (W : G.SavedRank k I.card)
    (hp : G.Packing k I) : I.card = Fintype.card E - W.test.card + k * G.rank W.test := by
  have h := hp.card_le_certificate (Finset.subset_univ _) W.test
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h
  exact le_antisymm h W.bound

variable [DecidableEq V] [Fintype V]

/-- Scan just the components of the saved edge set for a density violation. -/
noncomputable def witness (W : G.SavedRank k n) (hg : G.Loopless) (hh : n < Fintype.card E) :
    {U // U ∈ G.parts W.test ∧ G.Dense k U} :=
  let h := G.dense_of_deficiency hg W.bound hh
  ⟨h.choose, h.choose_spec⟩

end SavedRank

/-- For budgets zero and one the whole edge set gives a tight certificate. -/
def smallRank [DecidableEq E] {I : Finset E}
    (hk : k ≤ 1) (h : G.MaximumPacking k I) : G.SavedRank k I.card := by
  refine ⟨Finset.univ, ?_⟩
  rw [Finset.card_univ, Nat.sub_self, Nat.zero_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · simp
  · have he : k = 1 := by omega
    subst k
    rw [Nat.one_mul]
    exact G.rank_le fun S _ hs => h.2 S (packing_one_iff.mpr hs)

end GraphicMI.LGraph
