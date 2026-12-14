module

public import GraphicMI.Ram.FlowWidth

/-! A deterministic min-cost transshipment subroutine on word records,
uniform over vertex and arc orderings. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM MinCostFlow Filter FlowDriver

namespace FlowDriver

theorem reloc_no_rand (R b : ℕ) (s : Stmt) (hs : s.NoRand) :
    (relocStmt R b s).NoRand := by
  induction s with
  | rand => exact False.elim hs
  | seq s t h₁ h₂ | cond _ s t h₁ h₂ => exact ⟨h₁ hs.1,h₂ hs.2⟩
  | loop _ _ ih => exact ih hs
  | _ => exact True.intro

theorem deterministic {Q : Program} (hd : Q.IsDeterministic) (c : ℕ) :
    (prog Q c).IsDeterministic := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · simp only [front,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand
  · rcases List.mem_cons.mp hs with rfl | h
    · cases c <;> wram_no_rand
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact reloc_no_rand _ _ t (hd t ht)

end FlowDriver

universe u v

/-- A single program works for every numbering of the same network.
The exact optimum chosen is allowed to depend on the numbering. -/
def TableSolver : Prop :=
  ∃ P : Program, P.IsDeterministic ∧ ∀ (B : ℝ) (d : ℕ), ∃ c H : ℕ,
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ {V : Type u} {A : Type v} [Fintype A] [DecidableEq V] {n m : ℕ}
        (L : CostNetwork V A) (z : V → ℤ) (ι : V ≃ Fin n) (σ : A ≃ Fin m),
        let I := L.instanceD z ι σ
        let w := wordSize c (input N I)
        Fits N B d I → (∃ f, L.Sends z f) →
        w ≤ H * bits N ∧ ∃ g, L.Best z g ∧ ∀ ω, ∃ t,
          RunsTo w P (input N I) ω (result N I (L.arcValues ι σ g)) t ∧
          Real.log ((N : ℝ)+2)^k * t ≤ (localSize I : ℝ) * ((N : ℝ)+2)^δ

theorem table_solver_of_flow (hs : MinCostFlowStatement) : TableSolver.{u,v} := by
  obtain ⟨Q,c,K,ε,hd,hε,solve⟩ := hs
  refine ⟨prog Q c, deterministic hd c, fun B d => ?_⟩
  obtain ⟨D,hD⟩ := hosted_eventually Q c K ε hε [] B d
  refine ⟨scale D+4,widthBound D,fun k δ hδ => ?_⟩
  filter_upwards [hD k δ hδ, host_limit (widthBound D)] with N hb hN
  intro V A _ _ n m L z ι σ I w hf hex
  have hv := L.instanceD_valid z ι σ
  obtain ⟨out,t,hr,ha,hcost⟩ := solve I hv (fun _ => false)
  obtain ⟨f,hf',rfl⟩ := L.best_of_answer z ι σ hex ha
  obtain ⟨s,hh,hs⟩ := hb I hv hf _ ⟨t,hcost,runsTo_of_deterministic hd hr⟩
  obtain ⟨hw,hall⟩ := hh.fixed (L.outputD_readback ι σ z hf'.1.1) hN
  refine ⟨hw,f,hf',fun ω => ?_⟩
  obtain ⟨t',ht',hle⟩ := hall ω
  have hlog : 0 ≤ Real.log ((N : ℝ)+2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  exact ⟨t',ht',(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle)
    (pow_nonneg hlog k)).trans hs⟩

end GraphicMI.Ram
