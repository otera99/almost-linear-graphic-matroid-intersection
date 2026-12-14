module

public import GraphicMI.Ram.PackAvailable
public import GraphicMI.Ram.PackResult

/-! Theorem 3 for a single comparison RAM program. The solver
hypothesis is the existing deterministic minimum-cost flow statement. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM MinCostFlow

theorem source : Source (fun Q c => PackTrial.code Q c 27) := by
  intro Q p c D N b w k m n δ h hQ hp G a hm hk hu ha
  exact PackTrial.available h hQ hp G a hm hk hu (Nat.succ_pos _)
    (by rw [pow_one]; omega) (Nat.succ_pos _) ha

theorem algorithm_of_flow (h : MinCostFlowStatement) : Statement :=
  algorithm source (PackingBudget.uniform (ForestRound.uniform
    (Reduction.solver_of_circulation (circulation_of_flow h))))

end GraphicMI.Ram.PackCompare
