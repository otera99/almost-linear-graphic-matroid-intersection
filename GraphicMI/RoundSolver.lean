module

public import GraphicMI.Round
public import GraphicMI.CouplingSolver

/-!
# A fixed deterministic circulation program for all round plans

The running time here covers one call on the encoded network. The
construction of the input, the route decomposition and the outer loop
are separate from this statement.
-/

@[expose] public section

namespace GraphicMI

open MinCostFlow WordRAM Filter Topology

private theorem exec_irrel {p : Program} (hp : p.IsDeterministic)
    (w : ℕ) (ω ω' : ℕ → Bool) (fuel : ℕ) (s : Stmt) (hs : s.NoRand) :
    exec w p ω fuel s = exec w p ω' fuel s := by
  induction fuel generalizing s with
  | zero => funext st; rfl
  | succ fuel ih =>
    funext st
    cases s with
    | nop | assign | store | ret => rfl
    | rand => exact False.elim hs
    | seq s t =>
      simp only [exec, ih s hs.1, ih t hs.2]
    | cond e s t =>
      have h (v : ℕ) : (if v = 0 then t else s).NoRand := by
        split
        · exact hs.2
        · exact hs.1
      simp only [exec, fun v => ih _ (h v)]
    | loop e body =>
      simp only [exec, ih _ hs, ih body hs]
    | call r f args =>
      cases ha : evalArgs w st args with
      | none => simp only [exec, ha]
      | some vs =>
        cases h : p.procs[f]? with
        | none => simp only [exec, ha, h]
        | some b => simp only [exec, ha, h, ih b (hp b (List.mem_of_getElem? h))]

theorem runsTo_of_deterministic {p : Program} (hp : p.IsDeterministic)
    {w t : ℕ} {input out : List ℕ} {ω : ℕ → Bool} (h : RunsTo w p input ω out t)
    (ω' : ℕ → Bool) : RunsTo w p input ω' out t := by
  obtain ⟨fuel, hf⟩ := h
  refine ⟨fuel, ?_⟩
  unfold run at hf ⊢
  rwa [exec_irrel hp w ω' ω fuel _ (show (Stmt.call 0 0 [.const input.length]).NoRand from
    True.intro)]

namespace CostNetwork

variable {V A : Type*} [Fintype A] [DecidableEq V] {n m : ℕ}
  (N : CostNetwork V A) (ι : V ≃ Fin n) (σ : A ≃ Fin m)

def Computes (p : Program) (c : ℕ) (B : ℝ) (ε : ℕ → ℝ) (g : A → ℕ) : Prop :=
  let I := N.toInstance ι σ
  ∃ t : ℕ, (t : ℝ) ≤ timeBound B ε I ∧
    ∀ ω, RunsTo (wordSize c I.encode) p I.encode ω (N.output ι σ g) t

theorem Solves.fixed {N : CostNetwork V A} {ι : V ≃ Fin n} {σ : A ≃ Fin m}
    {p : Program} {c : ℕ} {B : ℝ} {ε : ℕ → ℝ}
    (hs : N.Solves ι σ p c B ε) (hd : p.IsDeterministic) :
    ∃ g, N.Minimizes g ∧ N.Computes ι σ p c B ε g := by
  obtain ⟨g, t, hrun, hmin, ht⟩ := hs (fun _ => false)
  exact ⟨g, hmin, t, ht, runsTo_of_deterministic hd hrun⟩

end CostNetwork

namespace RoundPlan

variable {V W E : Type*} [Fintype E] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {K M : ℕ} {w : E → ℤ}

def Realized (P : RoundPlan G H K M w) (p : Program) (c : ℕ) (B : ℝ) (ε : ℕ → ℝ) : Prop :=
  ∀ X Y (hX : G.SpanningForest X) (hY : H.SpanningForest Y),
    (Coupling.network (P.left X hX).net (P.right Y hY).net M w).Computes
      (Fintype.equivFin _) (Fintype.equivFin _) p c B ε (P.flow X Y hX hY)

universe u₁ a₁ r₁ u₂ a₂ r₂ v v' e

/-- A single word-RAM circulation program realizes the chosen optimum
in each valid state, independently of any perturbation or exchange tape. -/
theorem realized_plans (h : CirculationStatement) :
    ∃ (p : Program) (c : ℕ) (B : ℝ) (ε : ℕ → ℝ),
      p.IsDeterministic ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ {V : Type v} {W : Type v'} {E : Type e} [Fintype E] [DecidableEq E]
        (G : LGraph V E) (H : LGraph W E) (K M : ℕ) (w : E → ℤ)
        (L : ∀ X, G.SpanningForest X → RoundSide.{_, _, u₁, a₁, r₁} G X K)
        (R : ∀ Y, H.SpanningForest Y → RoundSide.{_, _, u₂, a₂, r₂} H Y K),
        ∃ P : RoundPlan.{u₁, a₁, r₁, u₂, a₂, r₂, _, _, _} G H K M w,
          P.left = L ∧ P.right = R ∧ P.Realized p c B ε := by
  obtain ⟨p, c, B, ε, det, lim, solve⟩ :=
    CostNetwork.solver_of_circulation.{max u₁ u₂, max e a₁ a₂} h
  refine ⟨p, c, B, ε, det, lim, ?_⟩
  intro V W E _ _ G H K M w L R
  have pick := fun X Y hX hY =>
    (solve (Coupling.network (L X hX).net (R Y hY).net M w)
      (Fintype.equivFin _) (Fintype.equivFin _)).fixed det
  refine ⟨⟨L, R, fun X Y hX hY => Classical.choose (pick X Y hX hY),
    fun X Y hX hY => (Classical.choose_spec (pick X Y hX hY)).1⟩, rfl, rfl, ?_⟩
  exact fun X Y hX hY => (Classical.choose_spec (pick X Y hX hY)).2

end RoundPlan

end GraphicMI
