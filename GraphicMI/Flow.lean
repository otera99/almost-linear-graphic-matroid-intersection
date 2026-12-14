module

public import MinCostFlow.Statement.Main

/-!
The interface to Theorem 6. GraphicMI.lean imports the solver proof.
Every call in Algorithm 1 has zero demand and
admits the all-zero circulation, so the infeasible output is impossible.
-/

@[expose] public section

namespace GraphicMI

open MinCostFlow WordRAM Filter Topology

/-- The orientation of the balance equation is outflow minus inflow. -/
theorem zero_feasible (I : Instance) (hd : ∀ v : Fin I.n, I.d v = 0)
    (hl : ∀ j, (I.edge j).lower = 0) (hu : ∀ j, 0 ≤ (I.edge j).upper) :
    I.IsFeasible (fun _ => 0) := by
  constructor
  · intro v
    simp [hd v]
  · intro j
    simp [hl j, hu j]

/-- Keep the encoded output, the same uniform program and the original cost bound.
The quantifiers over the program and the instance cannot be interchanged. -/
def CirculationStatement : Prop :=
  ∃ (P : Program) (c : ℕ) (K : ℝ) (ε : ℕ → ℝ),
    P.IsDeterministic ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ I : Instance, I.IsValid → (∀ v : Fin I.n, I.d v = 0) →
      (∀ j, (I.edge j).lower = 0) → (∀ j, 0 ≤ (I.edge j).upper) →
      ∀ ω, ∃ (f : Fin I.m → ℤ) (steps : ℕ),
        RunsTo (wordSize c I.encode) P I.encode ω
          (1 :: (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (f j)) steps ∧
        I.IsMinCostFlow (fun j => (f j : ℝ)) ∧
        (steps : ℝ) ≤ timeBound K ε I

theorem circulation_of_flow (h : MinCostFlowStatement) : CirculationStatement := by
  obtain ⟨P, c, K, ε, det, lim, solve⟩ := h
  refine ⟨P, c, K, ε, det, lim, ?_⟩
  intro I valid hd hl hu ω
  obtain ⟨out, steps, run, ans, bound⟩ := solve I valid ω
  rcases ans with ⟨_, impossible⟩ | ⟨f, opt, rfl⟩
  · exact (impossible _ (zero_feasible I hd hl hu)).elim
  · exact ⟨f, steps, run, opt, bound⟩

end GraphicMI
