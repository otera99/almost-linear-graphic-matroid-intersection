module

public import GraphicMI.TrialCalls

/-!
# Linking the circulation solver to Theorem 1

One program, fixed before the input, computes all the circulations used
by the trial. Only solver calls on encoded inputs are charged here.
-/

@[expose] public section

namespace GraphicMI
open Filter Topology MinCostFlow WordRAM

universe u v e

structure FlowImplementation where
  program : Program
  c : ℕ
  K : ℝ
  ε : ℕ → ℝ
  deterministic : program.IsDeterministic
  tends : Tendsto ε atTop (𝓝 0)
  solve : ∀ {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
    [DecidableEq V] [DecidableEq W] [DecidableEq E]
    (G : LGraph V E) (H : LGraph W E) (N : ℕ) (hn : Fintype.card E ≤ N)
    (hl : G.Loopless) (hr : H.Loopless) (w : E → ℤ),
    {P : G.NetworkPlan H N w // P.left = G.side hl hn ∧ P.right = H.side hr hn ∧
      P.Realized program c K ε}

namespace FlowImplementation

theorem of_circulation (h : CirculationStatement) : Nonempty FlowImplementation.{u,v,e} := by
  obtain ⟨p,c,K,ε,hd,ht,solve⟩ :=
    RoundPlan.realized_plans.{max u e,max u e,u,max v e,max v e,v,u,v,e} h
  refine ⟨⟨p,c,K,ε,hd,ht,?_⟩⟩
  intro V W E _ _ _ _ _ _ G H N hn hl hr w
  let h := solve G H (classBudget N) N w (G.side hl hn) (H.side hr hn)
  exact ⟨h.choose,h.choose_spec⟩

variable (F : FlowImplementation.{u,v,e}) {V : Type u} {W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A : ℕ}

def plans (hn : Fintype.card E ≤ N) (w : G.Live H → ℤ) :=
  (F.solve (G.restrict (G.embed H)) (H.restrict (G.embed H)) N
    ((G.live_card H).trans hn) (G.left_loopless H) (G.right_loopless H) w).val

noncomputable def attempt (hn : Fintype.card E ≤ N) (a : E → ℤ) (b A : ℕ) :
    AlgorithmTape E N b A → Option (Finset E) :=
  G.preprocessed H (RoundPlan.attempt (F.plans G H hn)
    ((G.restrict (G.embed H)).start, (H.restrict (G.embed H)).start)
    (G.liveProfit H a) b A)

theorem guarantee (hn : Fintype.card E ≤ N) (hN : 2 ≤ N)
    {a : E → ℤ} (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (F.attempt G H hn a b A) (G.CommonOptimum H a) (N ^ b) := by
  apply G.preprocessed_guarantee H hN hb
  exact RoundPlan.attempt_guarantee (F.plans G H hn)
    ((G.live_card H).trans hn) ((G.live_card H).trans hn)
    ⟨LGraph.start_spanning _, LGraph.start_spanning _⟩ hN hb (G.liveProfit_le H hA)

/-- Uniform in all graphs of at most N labels, including removed loops and
arbitrarily many isolated vertices. This quantifies over rejection tapes too. -/
theorem calls (b d : ℕ) :
    ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
        [DecidableEq V] [DecidableEq W] [DecidableEq E]
        (G : LGraph V E) (H : LGraph W E) (hn : Fintype.card E ≤ N)
        (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ τ : AlgorithmTape E N b A,
          LGraph.NetworkPlan.TrialCalls (F.plans G H hn) F.program F.c D δ (G.liveProfit H a)
            (b := b) (A := A) (fun e => τ.1 e.val, τ.2) := by
  obtain ⟨D,hD⟩ := calls_eventually F.c F.K F.ε F.tends b d
  refine ⟨D, ?_⟩
  intro δ hδ
  filter_upwards [hD δ hδ, eventually_ge_atTop 2] with N ht hN
  intro A hA V W E _ _ _ _ _ _ G H hn a ha τ
  have hn' := (G.live_card H).trans hn
  exact LGraph.NetworkPlan.trial_calls (F.plans G H hn) hN hn' (G.left_loopless H)
    (G.right_loopless H) (fun w => (F.solve _ _ N hn' (G.left_loopless H)
      (G.right_loopless H) w).property) hA (fun e => ha e.val) (ht A hA) _

end FlowImplementation

end GraphicMI
