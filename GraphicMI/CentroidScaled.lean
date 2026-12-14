module

public import GraphicMI.CentroidTrial
public import GraphicMI.ScaledPair
public import GraphicMI.ScaledRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scaled updates with arbitrary enumerations

The permutations used in Euler halving may change the trajectories of
individual tapes. Equation (19) and the resulting rejection bound hold
for all enumerations. Both layouts and all three enumeration tables on
each side can depend on the current state.
-/

@[expose] public section

namespace GraphicMI.LGraph

set_option synthInstance.maxSize 8192

variable {V W E X : Type*} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E] {N A b k l d : ℕ}
  {G : LGraph V E} {H : LGraph W E} {T F : Finset E}

/-- Three arbitrary dense numberings for an indexed Euler update. -/
structure IndexedScene (G : LGraph V E) (T : Finset E) (N : ℕ) extends Scene G T N where
  q : ℕ
  n : ℕ
  m : ℕ
  labels : E ≃ Fin q
  nodes : Gates.Node E ↥T shape.Gate ≃ Fin n
  arcs : (Gates.Arc E ↥T shape.Gate ⊕ E) ≃ Fin m

namespace IndexedScene

variable (L : IndexedScene G T N)

noncomputable def advance (F : Finset E) (f : L.Arc → ℕ)
    (hd : 0 < d) (j : Fin (2 * d * classBudget N)) : Finset E :=
  let z := (L.shape.layout L.num).scaledMaskUpdate L.labels L.nodes L.arcs
    (ExchangeMask.encode L.labels T) (fun e => decide (e ∈ F))
    ((1 + Nat.clog 2 (2*N)) * T.card) f hd j
  ExchangeMask.support L.labels z.1

theorem drift {f : L.Arc → ℕ} (hf : (L.shape.gates.network d N).Routes F f)
    (hd : 0 < d) :
    (∀ j, G.SpanningForest (L.advance F f hd j)) ∧
    ∀ e, (1 - scaledStep N) * (d * (edgeIndicator T e : ℝ)) +
        scaledStep N * (edgeIndicator F e : ℝ) ≤
      d * mean (fun _ => 1 / ((2 * d * classBudget N : ℕ) : ℝ))
        (fun j => edgeIndicator (L.advance F f hd j) e) := by
  have h := (L.shape.layout L.num).scaledMaskUpdate_spec L.nodes L.arcs
    (ExchangeMask.support_encode L.labels T) (active := fun e => decide (e ∈ F)) (by simp)
    L.tree.tree hf L.shape.gate_bound hd (classBudget_pos N)
  refine ⟨fun j => (h.1 j).1, fun e => ?_⟩
  rw [mean, ← Finset.mul_sum, ← Int.cast_sum]
  have hc : ((2 * (d : ℤ) * classBudget N - d) * edgeIndicator T e + edgeIndicator F e : ℤ) ≤
      ∑ j, edgeIndicator (L.advance F f hd j) e := h.2 e
  have hreal := Int.cast_le (R := ℝ) |>.mpr hc
  push_cast at hreal
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK' : 0 < (classBudget N : ℝ) := Nat.cast_pos.mpr (classBudget_pos N)
  unfold scaledStep
  push_cast
  field_simp
  linarith

end IndexedScene

structure IndexedTurn (P : ScaledModel E X k l) (w : X → ℤ) (N : ℕ) (s : ScaledState G H) where
  L : IndexedScene G s.1.val N
  R : IndexedScene H s.2.val N
  candidate : Finset X
  upper : P.valid candidate ∧ ∀ J, P.legal J → (∑ e ∈ J, w e) ≤ ∑ e ∈ candidate, w e
  left : L.Arc → ℕ
  right : R.Arc → ℕ
  route₁ : (L.shape.gates.network k N).Routes (P.left candidate) left
  route₂ : (R.shape.gates.network l N).Routes (P.right candidate) right

namespace IndexedTurn

variable {s : ScaledState G H} {w : X → ℤ} {P : ScaledModel E X k l}

noncomputable def turn (t : IndexedTurn P w N s) (hk : 0 < k) (hl : 0 < l) :
    ScaledTurn P w N s where
  candidate := t.candidate
  upper := t.upper
  next₁ j := ⟨_,(t.L.drift t.route₁ hk).1 j⟩
  next₂ j := ⟨_,(t.R.drift t.route₂ hl).1 j⟩
  drift₁ := (t.L.drift t.route₁ hk).2
  drift₂ := (t.R.drift t.route₂ hl).2

noncomputable def pair (L : IndexedScene G s.1.val N) (R : IndexedScene H s.2.val N)
    (hN : Fintype.card E ≤ N) (w : E → ℤ) {g : Coupling.Arc E L.Arc R.Arc → ℕ}
    (hg : (Coupling.network (L.shape.gates.network k N)
      (R.shape.gates.network l N) N w).Minimizes g) :
    IndexedTurn (ScaledModel.pair G H k l) w N s :=
  let h := L.shape.realization.scaled_optimal R.shape.realization hN hg
  ⟨L,R,Coupling.selected g,⟨trivial,fun J hj => h.2.2 J hj.1 hj.2⟩,
    Coupling.left g,Coupling.right g,h.1,h.2.1⟩

noncomputable def split {s : ScaledState G G}
    (L : IndexedScene G s.1.val N) (R : IndexedScene G s.2.val N)
    (hN : Fintype.card (E ⊕ E) ≤ N) (w : E ⊕ E → ℤ)
    {g : ScaledSplit.Arc E L.Arc R.Arc → ℕ}
    (hg : (ScaledSplit.network (L.shape.gates.network k N)
      (R.shape.gates.network l N) N w).Minimizes g) :
    IndexedTurn (ScaledModel.split G k l) w N s :=
  let h := L.shape.realization.split_optimal R.shape.realization hN hg
  ⟨L,R,Coupling.selected g,⟨h.1,h.2.2.2⟩,ScaledSplit.left g,ScaledSplit.right g,h.2.1,h.2.2.1⟩

variable (hk : 0 < k) (hl : 0 < l)
  (states : ∀ s : ScaledState G H, P.state₁ s.1.val ∧ P.state₂ s.2.val)
  (choose : ∀ (w : X → ℤ) (s : ScaledState G H), IndexedTurn P w N s)

noncomputable def plan (w : X → ℤ) :
    ScaledPlan P (ScaledState G H) w (scaledStep N) (scaledAlphabet k l N) :=
  ScaledTurn.plan hk hl states (fun s => (choose w s).turn hk hl)

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem dominates (hN : Fintype.card X ≤ N) (a : X → ℤ)
    (τ : ScaledInput X (scaledAlphabet k l N) N b A) (I : Finset X) (hi : P.legal I) :
    (∑ e ∈ I, a e) ≤ ∑ e ∈ ScaledPlan.run (plan hk hl states choose) a b A τ, a e :=
  ScaledPlan.dominates _ _ hN τ I hi

theorem guarantee [NeZero k] [NeZero l]
    (hN : Fintype.card X ≤ N) (hn : 2 ≤ N) (hb : 0 < b)
    {a : X → ℤ} (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (ScaledPlan.attempt (plan hk hl states choose) a b A)
      (fun I => P.legal I ∧ ∀ J, P.legal J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e) (N ^ b) :=
  ScaledPlan.guarantee _ _ hN hn hb hA

end IndexedTurn

end GraphicMI.LGraph
