module

public import GraphicMI.CentroidLayout
public import GraphicMI.RoundAlgorithm

/-!
# A trial with arbitrary layouts and computed decoding

The selector, the branch numbering and the optimal integral circulation
may depend on both current forests and the perturbed weights. The next
forests use the specific row and class computed from that circulation.
No choice of a decoded exchange geometry is used in the transition.
-/

@[expose] public section

namespace GraphicMI.LGraph

set_option synthInstance.maxSize 8192

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E] {N A b : ℕ}
  {G : LGraph V E} {H : LGraph W E} {X Y F : Finset E} {w : E → ℤ}

structure Scene (G : LGraph V E) (X : Finset E) (N : ℕ) where
  tree : TreeCuts G X
  shape : tree.Arrangement N
  num : Option E ↪ ℕ

namespace Scene

noncomputable def ofSelector (hG : G.Loopless) (hN : Fintype.card E ≤ N)
    (hX : G.SpanningForest X) (s : TreeCuts.Selector G X) (num : Option E ↪ ℕ) :
    Scene G X N :=
  ⟨G.treeCuts hX, s.arrange (G.treeCuts hX) hG (X.card_le_univ.trans hN), num⟩

variable (L : Scene G X N)
abbrev Arc := Gates.Arc E ↥X L.shape.Gate

noncomputable def out (f : L.Arc → ℕ) (e : E) :=
  (L.shape.realization.row ((1 + Nat.clog 2 (2*N)) * X.card) f e).1

noncomputable def tag (f : L.Arc → ℕ) :=
  (L.shape.layout L.num).rowTag f

theorem update {f : L.Arc → ℕ} (hf : (L.shape.gates.network 1 N).Routes F f) :
    ValidAssignment X F (L.out f) ∧
      ∀ j, G.SpanningForest (exchanged X (exchangeClass F (L.tag f) j) (L.out f)) := by
  obtain ⟨D,ho,ht,_⟩ := (L.shape.layout L.num).row_decode hf L.shape.gate_bound
    (classBudget_pos N)
  unfold out tag
  rw [← ho, ← ht]
  exact ⟨D.valid L.tree.tree.1, D.preserve L.tree.tree (classBudget_pos N)⟩

end Scene

structure Joint (G : LGraph V E) (H : LGraph W E) (X Y : Finset E) (N : ℕ) (w : E → ℤ) where
  L : Scene G X N
  R : Scene H Y N
  flow : Coupling.Arc E L.Arc R.Arc → ℕ
  optimum : (Coupling.network (L.shape.gates.network 1 N)
    (R.shape.gates.network 1 N) N w).Minimizes flow

namespace Joint

set_option synthInstance.maxSize 8192 in
/-- A mathematical instance. A solver-supplied minimizer can be inserted
directly into `Joint` instead. -/
noncomputable def solve (L : Scene G X N) (R : Scene H Y N) (w : E → ℤ) : Joint G H X Y N w :=
  let h := (Coupling.network (L.shape.gates.network 1 N)
    (R.shape.gates.network 1 N) N w).minimizer_exists
  ⟨L,R,h.choose,h.choose_spec⟩

variable (d : Joint G H X Y N w)

noncomputable def round : ExchangeRound E (classBudget N) where
  candidate := Coupling.selected d.flow
  out₁ := d.L.out (Coupling.left d.flow)
  out₂ := d.R.out (Coupling.right d.flow)
  tag₁ := d.L.tag (Coupling.left d.flow)
  tag₂ := d.R.tag (Coupling.right d.flow)

theorem spec (hN : Fintype.card E ≤ N) :
    (∀ J, G.Forest J ∧ H.Forest J → (∑ e ∈ J, w e) ≤ ∑ e ∈ d.round.candidate, w e) ∧
    ValidAssignment X d.round.candidate d.round.out₁ ∧
    ValidAssignment Y d.round.candidate d.round.out₂ ∧
    ∀ j k, G.SpanningForest (d.round.next₁ X j) ∧ H.SpanningForest (d.round.next₂ Y k) := by
  obtain ⟨hl,hr,hopt⟩ := Coupling.optimal _ _ _ _ hN _ d.optimum
  obtain ⟨l₁,l₂⟩ := d.L.update hl
  obtain ⟨r₁,r₂⟩ := d.R.update hr
  refine ⟨?_, l₁, r₁, fun j k => ⟨l₂ j,r₂ k⟩⟩
  rintro J ⟨hG,hH⟩
  exact hopt J (d.L.shape.realization.route_forest (J.card_le_univ.trans hN) hG)
    (d.R.shape.realization.route_forest (J.card_le_univ.trans hN) hH)

end Joint

/-- The tape is not an argument. Decisions may use the perturbed weights
and both current spanning forests. -/
abbrev Policy (G : LGraph V E) (H : LGraph W E) (N : ℕ) :=
  ∀ (w : E → ℤ) X Y, G.SpanningForest X → H.SpanningForest Y → Joint G H X Y N w

namespace Policy

variable (p : Policy G H N)

noncomputable def step (w : E → ℤ) (X Y : Finset E) : ExchangeRound E (classBudget N) := by
  classical
  exact if h : G.SpanningForest X ∧ H.SpanningForest Y then
    (p w X Y h.1 h.2).round
  else ⟨∅,id,id,fun _ => ⟨0,classBudget_pos N⟩,fun _ => ⟨0,classBudget_pos N⟩⟩

theorem spec (hN : Fintype.card E ≤ N) (w : E → ℤ) :
    ExchangeSpec G.Forest H.Forest (fun X Y => G.SpanningForest X ∧ H.SpanningForest Y)
      w (step p w) := by
  classical
  have he (X Y) (h : G.SpanningForest X ∧ H.SpanningForest Y) :
      step p w X Y = (p w X Y h.1 h.2).round := by rw [step,dite_eq_left h]
  refine ⟨fun _ _ h => ⟨h.1.1,h.2.1⟩,?_,?_,?_,?_⟩
  · intro X Y h
    rw [he X Y h]
    exact ((p w X Y h.1 h.2).spec hN).1
  · intro X Y h
    rw [he X Y h]
    exact ((p w X Y h.1 h.2).spec hN).2.1
  · intro X Y h
    rw [he X Y h]
    exact ((p w X Y h.1 h.2).spec hN).2.2.1
  · intro X Y h
    rw [he X Y h]
    exact ((p w X Y h.1 h.2).spec hN).2.2.2

noncomputable def attempt (X Y : Finset E) (a : E → ℤ) (b A : ℕ) :=
  open Classical in algorithmAttempt G.Forest H.Forest a N b A (step p) (X,Y)

theorem guarantee (hN : Fintype.card E ≤ N) (hsize : 2 ≤ N) (hb : 0 < b)
    (hX : G.SpanningForest X) (hY : H.SpanningForest Y)
    {a : E → ℤ} (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (attempt p X Y a b A) (G.CommonOptimum H a) (N ^ b) := by
  classical
  exact algorithm_restart (step := step p) (init := (X,Y)) hN hsize hb hA
    (fun _ => spec p hN _) ⟨hX,hY⟩
    (fun _ _ h hF => hF.mono h) (fun _ _ h hF => hF.mono h) (G.weightSplitting H)

end Policy

end GraphicMI.LGraph
