module

public import GraphicMI.CentroidBilling

/-!
# Algorithm 1 with solver tables in caller-supplied order

All claims below refer to the actual two spanning forests before each
round, including rounds on eventually rejected tapes. The flow used by
the class update is the flow returned on the designated word records.
-/

@[expose] public section

namespace GraphicMI.Ram

open LGraph WordRAM

universe v w e

set_option synthInstance.maxSize 8192

variable {V : Type v} {W : Type w} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {X Y : Finset E} {N b A d D j : ℕ} {δ : ℝ}

structure PairTables (G : LGraph V E) (H : LGraph W E) (X Y : Finset E) (N : ℕ) where
  L : Scene G X N
  R : Scene H Y N
  order : PairOrder L R

namespace PairTables

variable (Z : PairTables G H X Y N) (p : Program) (c : ℕ)

noncomputable def net (k l : ℕ) (a : E → ℤ) :=
  Coupling.network (Z.L.shape.gates.network k N) (Z.R.shape.gates.network l N) N a

noncomputable def joint (a : E → ℤ) : Joint G H X Y N a :=
  let r := Z.order.dispatch (Z.net 1 1 a) p c N
  ⟨Z.L,Z.R,r.flow,r.optimal⟩

abbrev Build (G : LGraph V E) (H : LGraph W E) (N : ℕ) :=
  (E → ℤ) → ∀ X Y, G.SpanningForest X → H.SpanningForest Y → PairTables G H X Y N

variable (build : Build G H N)

noncomputable def policy : Policy G H N :=
  fun a X Y hx hy => (build a X Y hx hy).joint p c a

theorem guarantee (hN : Fintype.card E ≤ N) (hn : 2 ≤ N) (hb : 0 < b)
    (hx : G.SpanningForest X) (hy : H.SpanningForest Y)
    {a : E → ℤ} (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (Policy.attempt (policy p c build) X Y a b A)
      (G.CommonOptimum H a) (N ^ b) :=
  Policy.guarantee _ hN hn hb hx hy ha

/-- The arguments to the solver and the ordering of its output correspond
to the selected layout at the actual state. -/
def Calls (D j : ℕ) (δ : ℝ) (X Y : Finset E) (a : E → ℤ) (τ : AlgorithmTape E N b A) :=
  let w := perturb a N τ.1
  let step := Policy.step (policy p c build) w
  Transcript N (Fintype.card E) (trialRounds N b A) j δ fun i t =>
    let U := trialLeft step (X,Y) i.val τ.2
    let S := trialRight step (X,Y) i.val τ.2
    ∃ (hu : G.SpanningForest U) (hs : H.SpanningForest S),
      let Z := build w U S hu hs
      Z.order.Delivered (Z.net 1 1 w) p c D N t

theorem calls (h : Budget.{max v w e,max v w e} p c D N b d j δ)
    (hN : Fintype.card E ≤ N) (hx : G.SpanningForest X) (hy : H.SpanningForest Y)
    (hA : A ≤ N ^ d) (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)
    (τ : AlgorithmTape E N b A) : Calls p c build D j δ X Y a τ := by
  let w := perturb a N τ.1
  let step := Policy.step (policy p c build) w
  unfold Calls
  dsimp only
  refine transcript ?_
  intro i
  let U := trialLeft step (X,Y) i.val τ.2
  let S := trialRight step (X,Y) i.val τ.2
  obtain ⟨hu,hs⟩ : G.SpanningForest U ∧ H.SpanningForest S :=
    (Policy.spec (policy p c build) hN w).invariant (init := (X,Y)) ⟨hx,hy⟩ i.val τ.2
  let Z := build w U S hu hs
  have hn : 1 ≤ N := by have := h.1; omega
  have hf := pair_conforms Z.L Z.R Z.order h.1 hN hn hn hA a ha τ.1
  have ht := h.2 A hA _ (le_max_left _ _) Z.order (Z.net 1 1 w) _ hf
  exact ⟨(Z.order.dispatch (Z.net 1 1 w) p c N).time, ⟨hu,hs,ht.1⟩, ht.2⟩

end PairTables

end GraphicMI.Ram
