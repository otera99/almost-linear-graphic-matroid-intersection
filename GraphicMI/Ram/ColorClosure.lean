module

public import GraphicMI.Ram.ColorOrder

/-!
# Dense witnesses by path closure

Start at the two endpoints of an omitted edge. Close under taking
the parent in every color, with all trees rooted at the first endpoint.
The tight set supplied by matroid union is a proof invariant only.
-/

@[expose] public section
namespace GraphicMI.LGraph.Blocks
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : LGraph V E} {k : ℕ} {I : Finset E} (B : G.Blocks k I)

def Closed (d : Fin k → V → ℕ) (U : Finset V) : Prop :=
  ∀ i, ∀ z ∈ U, ∀ y, G.Earlier (B.assign i) (d i) z y → y ∈ U

theorem closure_dense (hm : G.MaximumPacking k I) (hg : G.Loopless)
    {e : E} (he : e ∉ I) {d : Fin k → V → ℕ}
    (h : ∀ i, G.Discovery (B.assign i) (G.src e) (d i)) (U : Finset V)
    (hx : G.src e ∈ U) (hy : G.dst e ∈ U) (hc : B.Closed d U)
    (hs : ∀ S : Finset V, G.src e ∈ S → G.dst e ∈ S → B.Closed d S → U ⊆ S) :
    G.Dense k U := by
  obtain ⟨J,hJ⟩ := B.tight_of_maximum hm
  have hu : U ⊆ G.part J (G.src e) := by
    refine hs _ (G.part_self _ _) (G.mem_part.mpr (.edge e (hJ.missing _ he))) ?_
    intro i z hz y ha
    exact G.mem_part.mpr (joined_mono ((h i).inside (B.independent i) Finset.inter_subset_left
      (hJ.joined i (G.mem_part.mp hz)) ha) Finset.inter_subset_right)
  have hall (i : Fin k) : U.card - 1 ≤ (B.assign i ∩ G.internal U).card := by
    refine (h i).count (B.independent i) U (hc i) ?_
    intro z hz
    exact joined_mono (hJ.joined i (G.mem_part.mp (hu hz))) Finset.inter_subset_left
  have hle : k * (U.card - 1) ≤ (I ∩ G.internal U).card := by
    rw [B.sum_inter]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hall i)
  refine ⟨Finset.one_lt_card.mpr ⟨_,hx,_,hy,hg e⟩,hle.trans_lt (Finset.card_lt_card ?_)⟩
  refine ⟨Finset.inter_subset_right,?_⟩
  exact fun hz => he (Finset.mem_inter.mp (hz (G.mem_internal.mpr ⟨hx,hy⟩))).1

end GraphicMI.LGraph.Blocks
