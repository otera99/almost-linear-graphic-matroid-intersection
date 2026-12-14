module

public import GraphicMI.Ram.ReductionBudget

/-! Attach the program that constructs and solves each network to the
actual output selected by the centroid policy. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM WordRAM.Sep MinCostFlow FlowDriver

variable {Q : Program} {c D N t m o g h j k l M : ℕ}
    {V A : Type*} [Fintype A] [DecidableEq V] (ord : CodeOrder V A) (P : CostNetwork V A)

noncomputable def values (Q : Program) (c D N : ℕ) :=
  P.arcValues ord.nodes ord.arcs (answer ord P Q c D N).flow

/-- A relocatable implementation at either entry point, with all code
including the solver supplied by the same explicit list. -/
def Implements (Q : Program) (c D N offset time : ℕ) (S : ℕ → Spec (List ℕ)) :=
  ∀ {p : Program} {f w : ℕ}, p.HasAt f (code Q c f) →
    (scale D+1)*bits N ≤ w → w ≤ bits N / 4000 * bits N →
    Meets w p (f+offset) ((S w).withCost fun _ _ => time)

theorem pair_cost {L : SideBuffer m o g} {R : SideBuffer m h j} {C : CostBuffer m}
    (hs : localSize (pairInstance L R C k l M) ≤ t) :
    pairBuildTime m o g h j + t + 50 ≤ 1001*t := by
  simp only [localSize,pairInstance,circulationRows,Instance.m,length_pairEdges] at hs
  unfold pairBuildTime pairNodes
  omega

theorem split_cost {L : SideBuffer m o g} {R : SideBuffer m h j} {C E : CostBuffer m}
    (hs : localSize (splitInstance L R C E k l M) ≤ t) :
    splitBuildTime m o g h j + t + 50 ≤ 1001*t := by
  simp only [localSize,splitInstance,circulationRows,Instance.m,length_splitEdges] at hs
  unfold splitBuildTime splitNodes
  omega

theorem Receipt.pair {L : SideBuffer m o g} {R : SideBuffer m h j} {C : CostBuffer m}
    (hr : Receipt ord P Q c D N t) (he : ord.instanceOf P = pairInstance L R C k l M) :
    Implements Q c D N 0 (1001*t)
      (fun w => pairSpec w c L R C k l M (values ord P Q c D N)) := by
  intro p f w hp hw hlim
  have hh := hr.1
  have hx := P.output_readback ord.nodes ord.arcs (answer ord P Q c D N).optimal.1.1
  change Readback (ord.instanceOf P) _ _ at hx
  rw [he] at hh hx
  exact (solvePair_meets hp hh hx le_rfl hw hlim).withCost_mono
    (fun _ _ => pair_cost (size_le_time hh))

theorem Receipt.split {L : SideBuffer m o g} {R : SideBuffer m h j} {C E : CostBuffer m}
    (hr : Receipt ord P Q c D N t) (he : ord.instanceOf P = splitInstance L R C E k l M) :
    Implements Q c D N 1 (1001*t)
      (fun w => splitSpec w c L R C E k l M (values ord P Q c D N)) := by
  intro p f w hp hw hlim
  have hh := hr.1
  have hx := P.output_readback ord.nodes ord.arcs (answer ord P Q c D N).optimal.1.1
  change Readback (ord.instanceOf P) _ _ at hx
  rw [he] at hh hx
  exact (solveSplit_meets hp hh hx le_rfl hw hlim).withCost_mono
    (fun _ _ => split_cost (size_le_time hh))

end GraphicMI.Ram.Reduction
