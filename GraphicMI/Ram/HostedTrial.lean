module

public import GraphicMI.Ram.FlowCall
public import GraphicMI.FlowImplementation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cumulative cost of Algorithm 1's linked calls on one trial,
including the runner's input scan and copy. -/

@[expose] public section
namespace GraphicMI
open Filter Topology WordRAM MinCostFlow

namespace Ram

theorem absorb (N R t : ℕ) {I : Instance} {B δ : ℝ} {d : ℕ}
    (h : Fits N B d I) (hL : max 1 (2*B) ≤ Real.log ((N : ℝ) + 2))
    (hr : (R : ℝ) ≤ Real.log ((N : ℝ) + 2) ^ 3)
    (ht : Real.log ((N : ℝ) + 2) ^ 5 * t ≤ (localSize I : ℝ) * ((N : ℝ) + 2) ^ δ) :
    (R : ℝ) * t ≤ ((N : ℝ) + 2) ^ (1 + δ) := by
  let X := (N : ℝ) + 2
  let L := Real.log X
  have hx : 0 < X := by unfold X; positivity
  obtain ⟨hl,hb⟩ := max_le_iff.mp hL
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hi : (localSize I : ℝ) ≤ L^2 * X := by
    have hs := add_le_add h.1 h.2.1
    unfold localSize
    push_cast
    refine le_trans (by linarith : (I.n : ℝ) + I.m + 2 ≤ X * (2*B*L)) ?_
    rw [mul_comm (L^2),pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hl'.le) hx.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl')
  calc
    _ ≤ L^2 * (L^3 * t) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = L^5 * t := by ring
    _ ≤ _ := ht
    _ ≤ (L^2 * X) * X^δ := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hx.le _)
    _ = L^2 * X^(1+δ) := by rw [mul_assoc,Real.rpow_add hx,Real.rpow_one]

end Ram

universe u v e
namespace FlowImplementation

variable (F : FlowImplementation.{u,v,e}) {V : Type u} {W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A : ℕ}

def RoundCalls (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A)
    (args : List Expr) (D : ℕ) (t : Fin (trialRounds N b A) → ℕ) : Prop :=
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let w := perturb (G.liveProfit H a) N (fun i => τ.1 i.val)
  let P := F.plans G H hn w
  let state := trialState (P.step (classBudget_pos N)) (L.start,R.start) τ.2
  ∀ i : Fin (trialRounds N b A), ∃ (hx : L.SpanningForest (state i.val).1) (hy : R.SpanningForest (state i.val).2),
        let net := Coupling.network (P.left _ hx).net (P.right _ hy).net N w
        Ram.Hosted F.program F.c D N args
          (net.toInstance (Fintype.equivFin _) (Fintype.equivFin _))
          (net.output (Fintype.equivFin _) (Fintype.equivFin _) (P.flow _ _ hx hy)) (t i)

def HostedTrial (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A)
    (args : List Expr) (D : ℕ) (δ : ℝ) : Prop :=
  ∃ t : Fin (trialRounds N b A) → ℕ,
    (∑ i, (t i : ℝ)) ≤ ((N : ℝ) + 2) ^ (1 + δ) ∧ F.RoundCalls G H hn a τ args D t

theorem hosted_trials (args : List Expr) (b d : ℕ) :
    ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
        [DecidableEq V] [DecidableEq W] [DecidableEq E]
        (G : LGraph V E) (H : LGraph W E) (hn : Fintype.card E ≤ N)
        (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ τ : AlgorithmTape E N b A, F.HostedTrial G H hn a τ args D δ := by
  let B : ℝ := 13*48
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := Ram.hosted_eventually F.program F.c F.K F.ε F.tends args B (b+d+8+1)
  refine ⟨D, ?_⟩
  intro δ hδ
  filter_upwards [hD 5 δ hδ,trialRounds_eventually b d,eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (max 1 (2*B)))]
      with N hc hr hN hL
  intro A hA V W E _ _ _ _ _ _ G H hn a ha τ
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let w := perturb (G.liveProfit H a) N (R := perturbRange N b) (fun i => τ.1 i.val)
  let P := F.plans G H hn w
  let state := trialState (P.step (classBudget_pos N)) (L.start,R.start) τ.2
  have hn' := (G.live_card H).trans hn
  have ⟨hl,hr',hreal⟩ := (F.solve L R N hn' (G.left_loopless H) (G.right_loopless H) w).property
  change P.left = _ at hl
  change P.right = _ at hr'
  change P.Realized _ _ _ _ at hreal
  have valid (i : Fin (trialRounds N b A)) : L.SpanningForest (state i.val).1 ∧
      R.SpanningForest (state i.val).2 :=
    (P.spec (classBudget_pos N) hn').invariant (init := (L.start,R.start))
      ⟨L.start_spanning,R.start_spanning⟩ i.val τ.2
  let net i := Coupling.network (P.left _ (valid i).1).net (P.right _ (valid i).2).net N w
  let inp i := (net i).toInstance (Fintype.equivFin _) (Fintype.equivFin _)
  let out i := (net i).output (Fintype.equivFin _) (Fintype.equivFin _)
    (P.flow _ _ (valid i).1 (valid i).2)
  have h (i : Fin (trialRounds N b A)) :
      ∃ t : ℕ, Ram.Hosted F.program F.c D N args (inp i) (out i) t ∧
      (trialRounds N b A : ℝ) * t ≤ ((N : ℝ) + 2) ^ (1+δ) := by
    have hf : Fits N B (b+d+8+1) (inp i) := by
      unfold inp net
      rw [hl,hr']
      exact LGraph.network_fits hN hn' (G.left_loopless H) (G.right_loopless H)
        (valid i).1 (valid i).2 hA (G.liveProfit H a) (fun e => ha e.val) (fun e => τ.1 e.val)
    obtain ⟨t,hhost,hcost⟩ := hc (inp i) ((net i).toInstance_valid _ _) hf (out i)
      (hreal _ _ (valid i).1 (valid i).2)
    exact ⟨t,hhost,Ram.absorb _ _ _ hf hL (hr A hA) hcost⟩
  choose t ht' hc' using h
  exact ⟨t,sum_calls t (Real.rpow_nonneg (by positivity) _) hc',
    fun i => ⟨(valid i).1,(valid i).2,ht' i⟩⟩

end FlowImplementation
end GraphicMI
