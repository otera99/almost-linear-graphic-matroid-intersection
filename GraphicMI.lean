module

public import GraphicMI.Results
import MinCostFlow.Final.Theorem11Goals

/-!
# Almost-linear-time graphic matroid intersection and constructive arboricity

The four theorems below use the proved min-cost flow algorithm.
See GraphicMI/Results.lean for the combined statement and certificate verifiers.
-/

/-- All four running-time results, including the proof of the flow solver. -/
public theorem GraphicMI.paper_wordRAM : GraphicMI.Results :=
  GraphicMI.results_of_flow MinCostFlow.Final.DryRun.theorem_1_1_proved

/-- Theorem 1. Weighted graphic matroid intersection with a price split. -/
public theorem GraphicMI.theorem1_wordRAM : GraphicMI.Ram.Raw.Statement :=
  GraphicMI.paper_wordRAM.intersection

/-- Theorem 2. Constructive arboricity with a dense vertex set as a lower bound. -/
public theorem GraphicMI.theorem2_wordRAM : GraphicMI.Ram.ArborEntry.Statement :=
  GraphicMI.paper_wordRAM.arboricity

/-- Theorem 3. Maximum-weight and minimum-cost forest packing by comparisons. -/
public theorem GraphicMI.theorem3_comparisonRAM : GraphicMI.Ram.PackCompare.Statement :=
  GraphicMI.paper_wordRAM.packing

/-- Corollary 4. Intersection of two unions of graphic matroids. -/
public theorem GraphicMI.corollary4_wordRAM : GraphicMI.Ram.PairEntry.Statement :=
  GraphicMI.paper_wordRAM.pair

#print axioms GraphicMI.paper_wordRAM
#print axioms GraphicMI.theorem1_wordRAM
#print axioms GraphicMI.theorem2_wordRAM
#print axioms GraphicMI.theorem3_comparisonRAM
#print axioms GraphicMI.corollary4_wordRAM
