module

public import GraphicMI.Round
public import GraphicMI.GraphMatroid
public import GraphicMI.RestartAlgorithm

/-!
# Single-trial guarantees for labelled graphic intersection

The rejection bound uses Frank's integral weight splitting theorem.
The exactness proof also applies when a perturbation has several optima.
-/

@[expose] public section

namespace GraphicMI

variable {V W E : Type*}

def LGraph.CommonOptimum (G : LGraph V E) (H : LGraph W E) (a : E → ℤ) (I : Finset E) : Prop :=
  G.Forest I ∧ H.Forest I ∧
    ∀ J, G.Forest J ∧ H.Forest J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e

variable [Fintype E] [DecidableEq E] {G : LGraph V E} {H : LGraph W E}
  {N M b A : ℕ} {a : E → ℤ}

namespace RoundPlan

variable (P : ∀ w : E → ℤ, RoundPlan G H (classBudget N) M w)
  {init : Finset E × Finset E}

/-- Use the same plan for each occurrence of a given weight function.
Classical decidability of the forest test is sufficient for this semantic
statement about the algorithm. -/
noncomputable def attempt (init : Finset E × Finset E) (a : E → ℤ) (b A : ℕ) :
    AlgorithmTape E N b A → Option (Finset E) := by
  classical
  exact algorithmAttempt G.Forest H.Forest a N b A
    (fun w => (P w).step (classBudget_pos N)) init

theorem attempt_exact (hN : Fintype.card E ≤ N) (hM : Fintype.card E ≤ M)
    (hinit : G.SpanningForest init.1 ∧ H.SpanningForest init.2)
    (τ : AlgorithmTape E N b A) {I : Finset E} (h : attempt P init a b A τ = some I) :
    G.CommonOptimum H a I := by
  classical
  exact algorithm_exact (step := fun w => (P w).step (classBudget_pos N))
    (init := init) hN (fun _ => (P _).spec _ hM) hinit τ h

theorem attempt_rejections (b : ℕ) (hN : Fintype.card E ≤ N) (hM : Fintype.card E ≤ M)
    (hinit : G.SpanningForest init.1 ∧ H.SpanningForest init.2)
    (hpos : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) :
    (Finset.univ.filter (fun τ => attempt P init a b A τ = none)).card * N ^ b ≤
      Fintype.card (AlgorithmTape E N b A) := by
  classical
  exact algorithm_rejections (b := b) (step := fun w => (P w).step (classBudget_pos N))
    (init := init) hN hpos hA (fun _ => (P _).spec _ hM) hinit
    (fun _ _ h hF => hF.mono h) (fun _ _ h hF => hF.mono h) (G.weightSplitting H)

theorem attempt_guarantee (hN : Fintype.card E ≤ N) (hM : Fintype.card E ≤ M)
    (hinit : G.SpanningForest init.1 ∧ H.SpanningForest init.2)
    (hsize : 2 ≤ N) (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (attempt P init a b A) (G.CommonOptimum H a) (N ^ b) :=
  Restart.guarantee _ _ (hsize.trans (Nat.le_pow hb))
    (fun τ _ h => attempt_exact P hN hM hinit τ h)
    (attempt_rejections P b hN hM hinit (by omega) hA)

end RoundPlan

namespace LGraph

/-- This choice requires no hypothesis on connectivity or absence of loops. -/
noncomputable def start (G : LGraph V E) : Finset E :=
  Classical.choose G.exists_spanningForest

omit [DecidableEq E] in
theorem start_spanning (G : LGraph V E) : G.SpanningForest G.start :=
  Classical.choose_spec G.exists_spanningForest

variable (hG : ∀ X, G.SpanningForest X → Nonempty (RoundSide G X (classBudget N)))
  (hH : ∀ Y, H.SpanningForest Y → Nonempty (RoundSide H Y (classBudget N)))

/-- A semantic implementation using finite minimization, with return capacity N. -/
noncomputable def trial (a : E → ℤ) (b A : ℕ) : AlgorithmTape E N b A → Option (Finset E) :=
  RoundPlan.attempt (fun w => RoundPlan.ofSides N w hG hH) (G.start, H.start) a b A

theorem trial_exact (hN : Fintype.card E ≤ N) (τ : AlgorithmTape E N b A) {I : Finset E}
    (h : trial hG hH a b A τ = some I) : G.CommonOptimum H a I :=
  RoundPlan.attempt_exact _ hN hN ⟨G.start_spanning, H.start_spanning⟩ τ h

theorem trial_rejections (b : ℕ) (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (hA : ∀ e, a e ≤ (A : ℤ)) :
    (Finset.univ.filter (fun τ => trial hG hH a b A τ = none)).card * N ^ b ≤
      Fintype.card (AlgorithmTape E N b A) :=
  RoundPlan.attempt_rejections _ b hN hN ⟨G.start_spanning, H.start_spanning⟩ hpos hA

theorem trial_guarantee (hN : Fintype.card E ≤ N) (hsize : 2 ≤ N) (hb : 0 < b)
    (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (trial hG hH a b A) (G.CommonOptimum H a) (N ^ b) :=
  RoundPlan.attempt_guarantee _ hN hN ⟨G.start_spanning, H.start_spanning⟩ hsize hb hA

end LGraph

end GraphicMI
