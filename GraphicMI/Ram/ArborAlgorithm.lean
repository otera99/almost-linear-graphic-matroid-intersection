module

public import GraphicMI.Ram.ArborSolver
public import GraphicMI.Ram.ArborResult
public import GraphicMI.Ram.PackAvailable

/-! Theorem 2 from the deterministic minimum-cost flow statement.
Every nontrivial query invokes the same linked packing implementation. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM MinCostFlow

theorem source : Source (fun Q c => ArborTrial.code Q c 4) := by
  intro Q p c D N b w m n δ h hQ hp G hg hm hN hw
  refine ArborTrial.available G hp ?_ (by unfold ForestRound.exponent; omega)
    hw hm hN (Nat.succ_pos _) hg
  intro k hk hu
  exact PackTrial.available h hQ (ArborTrial.pack_at hp) G (fun _ => 1) (by omega) hk hu
    (Nat.succ_pos _) (by rw [pow_one]; omega) le_rfl (by simp)

theorem algorithm_of_flow (h : MinCostFlowStatement) : Statement :=
  algorithm source (PackingBudget.uniform (ForestRound.uniform
    (Reduction.solver_of_circulation (circulation_of_flow h))))

end GraphicMI.Ram.ArborEntry
