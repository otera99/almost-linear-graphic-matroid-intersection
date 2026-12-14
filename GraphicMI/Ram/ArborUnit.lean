module

public import GraphicMI.Ram.ArborContract
public import GraphicMI.Ram.ArborEstimate

/-! The zero- and one-forest queries consume no random bits. The
one-forest answer uses the same compact graph as the RAM computation. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM Sampling LGraph MeasureTheory

variable {n m N b k : ℕ} (G : LGraph (Fin n) (Fin m))

def empty : G.Packed 0 := ⟨∅,Blocks.empty G 0⟩

noncomputable def unit : G.Packed 1 :=
  ⟨selected (graph G) m,Blocks.leaf ((forest _).mp (selected_spanning (graph G)).1)⟩

def constant {α : Type*} (Y : α) : Attempt α where
  read _ := some (0,some Y)
  determined := by intro ω ω' q x h _; exact h
  done := Filter.Eventually.of_forall fun _ => ⟨0,some Y,rfl⟩

@[simp] theorem constant_read {α : Type*} (Y : α) (ω : Bits) :
    (constant Y).read ω = some (0,some Y) := rfl

theorem empty_maximum : G.MaximumPacking 0 (empty G).labels := by
  refine ⟨(empty G).blocks.packing,fun F h => ?_⟩
  rw [packing_zero_iff.mp h]
  simp

theorem unit_maximum : G.MaximumPacking 1 (unit G).labels := by
  refine ⟨(unit G).blocks.packing,fun F h => ?_⟩
  change F.card ≤ (selected (graph G) m).card
  have hf := (forest (G := G) F).mpr (packing_one_iff.mp h)
  rw [← (graph G).rank_forest hf,← LGraph.rank_eq_of_spanningForest (selected_spanning (graph G))]
  exact (graph G).rank_mono (Finset.subset_univ _)

theorem constant_estimate {α : Type*} {valid : α → Prop} {Y : α}
    (hv : valid Y) (hn : 2 ≤ N) :
    Estimate (constant Y) valid (fun _ => 0) 0 (N^(b+1)) := by
  refine ⟨?_,?_,hn.trans (Nat.le_pow (by omega)),Sampling.Budget.zero _⟩
  · intro ω q y he
    cases he
    exact hv
  · have he : (constant Y).failed = ∅ := by
      ext ω
      constructor
      · rintro ⟨q,h⟩
        cases h
      · exact fun h => h.elim
    simp [he]

theorem optimum_maximum {Y : G.Packed k} (h : Y.Optimal (fun _ => 1)) :
    G.MaximumPacking k Y.labels := by
  refine ⟨Y.blocks.packing,fun F hf => ?_⟩
  simpa using h F hf

end GraphicMI.Ram.ArborTrial
