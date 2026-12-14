module

public import GraphicMI.Network
public import GraphicMI.PreprocessTape

/-!
# Theorem 1, correctness and probability

All networks below are the centroid networks of the supplied graphs.
The implementation of this version selects a minimizing circulation
by finiteness. The correctness and rejection proofs work unchanged for
any choice of optimal integral circulation, via RoundPlan.attempt_guarantee.
-/

@[expose] public section
namespace GraphicMI.LGraph
universe u v e

variable {V : Type u} {W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A : ℕ}

abbrev NetworkPlan (G : LGraph V E) (H : LGraph W E) (N : ℕ) (w : E → ℤ) :=
  RoundPlan.{max u e, max u e, u, max v e, max v e, v, u, v, e}
    G H (classBudget N) N w

noncomputable def plan (hl : G.Loopless) (hr : H.Loopless) (hn : Fintype.card E ≤ N)
    (w : E → ℤ) : G.NetworkPlan H N w := by
  have solve := fun X Y hX hY =>
    (Coupling.network (G.side hl hn X hX).net (H.side hr hn Y hY).net N w).minimizer_exists
  exact ⟨G.side hl hn, H.side hr hn, fun X Y hX hY => Classical.choose (solve X Y hX hY),
    fun X Y hX hY => Classical.choose_spec (solve X Y hX hY)⟩

noncomputable def reducedAttempt (hn : Fintype.card E ≤ N) (a : E → ℤ) (b A : ℕ) :=
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  RoundPlan.attempt (L.plan R (G.left_loopless H) (G.right_loopless H)
    ((G.live_card H).trans hn)) (L.start, R.start) (G.liveProfit H a) b A

/-- One full trial. An output of none calls for a restart on a new tape. -/
noncomputable def intersection (hn : Fintype.card E ≤ N) (a : E → ℤ) (b A : ℕ) :
    AlgorithmTape E N b A → Option (Finset E) :=
  G.preprocessed H (G.reducedAttempt H hn a b A)

variable (hn : Fintype.card E ≤ N) {a : E → ℤ}

/-- Even the tapes on which isolation fails cannot cause a suboptimal return. -/
theorem intersection_exact (τ : AlgorithmTape E N b A) {I : Finset E}
    (h : G.intersection H hn a b A τ = some I) : G.CommonOptimum H a I := by
  apply G.preprocessed_exact H (attempt := G.reducedAttempt H hn a b A) _ τ h
  intro ω J hJ
  exact RoundPlan.attempt_exact _ ((G.live_card H).trans hn) ((G.live_card H).trans hn)
    ⟨start_spanning _,start_spanning _⟩ ω hJ

theorem intersection_rejections (hpos : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (Finset.univ.filter (fun τ => G.intersection H hn a b A τ = none)).card * N ^ b ≤
      Fintype.card (AlgorithmTape E N b A) := by
  apply G.preprocessed_rejections H
  exact RoundPlan.attempt_rejections _ b ((G.live_card H).trans hn) ((G.live_card H).trans hn)
    ⟨start_spanning _,start_spanning _⟩ hpos (G.liveProfit_le H hA)

/-- Exactness, the geometric tail for rejections, almost-sure termination
and bounds on the expected number and cost of attempts. -/
theorem intersection_guarantee (hsize : 2 ≤ N) (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.intersection H hn a b A) (G.CommonOptimum H a) (N ^ b) :=
  Restart.guarantee _ _ (hsize.trans (Nat.le_pow hb))
    (fun τ _ h => G.intersection_exact H hn τ h)
    (G.intersection_rejections H hn (by omega) hA b)

end GraphicMI.LGraph
