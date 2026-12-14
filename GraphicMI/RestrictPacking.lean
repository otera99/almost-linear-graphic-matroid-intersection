module

public import GraphicMI.PreprocessTape
public import GraphicMI.ScaledPacking

/-!
# Restricting the ground set of a forest packing

These lemmas transport packings of recursive subinstances back to the
original labels. For two graphs the removal of loops on either side
preserves all common packings and all restart guarantees.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V W E D Ω : Type*} [DecidableEq E] [DecidableEq D]
  (G : LGraph V E) (H : LGraph W E)

theorem Packing.map {G : LGraph V E} {f : D ↪ E} {k : ℕ} {I : Finset D}
    (hp : (G.restrict f).Packing k I) : G.Packing k (I.map f) := by
  obtain ⟨b, hf, hd, rfl⟩ := hp
  refine ⟨fun i => (b i).map f, fun i => (G.forest_restrict _ _).mp (hf i),
    fun _ _ hij => (Finset.disjoint_map f).mpr (hd hij), ?_⟩
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, x, hx, rfl⟩
    exact ⟨x, ⟨i, hi, hx⟩, rfl⟩
  · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
    exact ⟨i, hi, x, hx, rfl⟩

theorem packing_restrict (f : D ↪ E) (k : ℕ) (I : Finset D) :
    (G.restrict f).Packing k I ↔ G.Packing k (I.map f) := by
  refine ⟨Packing.map, ?_⟩
  intro hp
  by_cases h : 0 < k
  · obtain ⟨color, hc⟩ := (packing_iff_color h).mp hp
    apply Packing.of_color (color ∘ f)
    intro i
    rw [G.forest_restrict]
    have hi := hc i
    rw [Finset.filter_map] at hi
    exact hi
  · rw [Nat.eq_zero_of_not_pos h, packing_zero_iff] at hp ⊢
    exact Finset.map_eq_empty.mp hp

theorem packing_lift {k : ℕ} {S I : Finset E} (h : I ⊆ S) (hp : G.Packing k I) :
    ∃ J : Finset ↥S, (G.restrict (Function.Embedding.subtype (· ∈ S))).Packing k J ∧
      J.map (Function.Embedding.subtype (· ∈ S)) = I := by
  have he : (I.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = I :=
    Finset.subtype_map_of_mem (fun _ he => h he)
  exact ⟨_, (G.packing_restrict _ _ _).mpr (he.symm ▸ hp), he⟩

theorem Packing.no_loop {G : LGraph V E} {k : ℕ} {I : Finset E} (hp : G.Packing k I)
    {e : E} (he : e ∈ I) : G.src e ≠ G.dst e := by
  obtain ⟨b, hf, _, rfl⟩ := hp
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  exact (hf i).no_loop hi

theorem common_packing_lift {k l : ℕ} {I : Finset E}
    (hp : G.Packing k I) (hq : H.Packing l I) :
    ∃ J : Finset (G.Live H), J.map (G.embed H) = I := by
  classical
  exact ⟨I.subtype (G.Active H), Finset.subtype_map_of_mem
    (fun _ he => ⟨hp.no_loop he, hq.no_loop he⟩)⟩

def CommonPackingOptimum (k l : ℕ) (a : E → ℤ) (I : Finset E) : Prop :=
  G.Packing k I ∧ H.Packing l I ∧ ∀ J, G.Packing k J ∧ H.Packing l J →
    (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e

theorem commonPackingOptimum_live (k l : ℕ) (a : E → ℤ) (I : Finset (G.Live H)) :
    (G.restrict (G.embed H)).CommonPackingOptimum (H.restrict (G.embed H))
      k l (G.liveProfit H a) I ↔ G.CommonPackingOptimum H k l a (I.map (G.embed H)) := by
  constructor
  · rintro ⟨hG, hH, hopt⟩
    refine ⟨hG.map, hH.map, ?_⟩
    intro S hS
    obtain ⟨J, rfl⟩ := G.common_packing_lift H hS.1 hS.2
    rw [live_sum, live_sum]
    exact hopt J ⟨(G.packing_restrict _ _ _).mpr hS.1, (H.packing_restrict _ _ _).mpr hS.2⟩
  · rintro ⟨hG, hH, hopt⟩
    refine ⟨(G.packing_restrict _ _ _).mpr hG, (H.packing_restrict _ _ _).mpr hH, ?_⟩
    intro J hJ
    rw [← live_sum, ← live_sum]
    exact hopt _ ⟨hJ.1.map, hJ.2.map⟩

variable {k l N b A : ℕ} {a : E → ℤ}

section Restore

variable {attempt : Ω → Option (Finset (G.Live H))}

theorem restore_packing_exact (hex : ∀ ω I, attempt ω = some I →
    (G.restrict (G.embed H)).CommonPackingOptimum (H.restrict (G.embed H))
      k l (G.liveProfit H a) I)
    (ω : Ω) {J : Finset E} (h : G.restore H attempt ω = some J) :
    G.CommonPackingOptimum H k l a J := by
  obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (G.commonPackingOptimum_live H k l a I).mp (hex ω I hI)

theorem restore_packing_guarantee [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Nonempty Ω] (h : Restart.Guarantee attempt
      ((G.restrict (G.embed H)).CommonPackingOptimum (H.restrict (G.embed H))
        k l (G.liveProfit H a)) (N ^ b)) :
    Restart.Guarantee (G.restore H attempt) (G.CommonPackingOptimum H k l a) (N ^ b) :=
  h.map (Finset.map (G.embed H)) (fun I => (G.commonPackingOptimum_live H k l a I).mp)

end Restore

variable {attempt : AlgorithmTape (G.Live H) N b A → Option (Finset (G.Live H))}

theorem preprocessed_packing_exact (hex : ∀ ω I, attempt ω = some I →
    (G.restrict (G.embed H)).CommonPackingOptimum (H.restrict (G.embed H))
      k l (G.liveProfit H a) I)
    (τ : AlgorithmTape E N b A) {J : Finset E} (h : G.preprocessed H attempt τ = some J) :
    G.CommonPackingOptimum H k l a J :=
  G.restore_packing_exact H hex _ h

theorem preprocessed_packing_guarantee [Fintype E] [DecidablePred (G.Active H)]
    (hsize : 2 ≤ N) (hb : 0 < b)
    (h : Restart.Guarantee attempt
      ((G.restrict (G.embed H)).CommonPackingOptimum (H.restrict (G.embed H))
        k l (G.liveProfit H a)) (N ^ b)) :
    Restart.Guarantee (G.preprocessed H attempt) (G.CommonPackingOptimum H k l a) (N ^ b) :=
  (G.restore_packing_guarantee H h).prod (tapePartition (G.Active H) N b A)
    (hsize.trans (Nat.le_pow hb))

end GraphicMI.LGraph
