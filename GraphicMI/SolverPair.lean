module

public import GraphicMI.UnionIntersection
public import GraphicMI.SolverOracle

/-! The same fixed solver determines both the initial candidate and
the verifying recursive partitions in Corollary 4. -/

@[expose] public section
namespace GraphicMI.ScaledSolver
open LGraph

universe v e

variable (F : ScaledSolver.{max v e}) {V W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {k l N b A : ℕ}
  (hn : 2 * Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l) (hkl : k + l ≤ N)

noncomputable def both (a : E → ℤ) (b A : ℕ) (τ : PairInput (G.Live H) k l N b A) :
    Option (G.DoublePacking H k l) :=
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let hN : Fintype.card (G.Live H) ≤ N := (G.live_card H).trans (by omega)
  let Q := L.pairSchedule R (G.left_loopless H) (G.right_loopless H) hN hk hl
  (L.verifyPair R (Q.plan F)
    (F.oracle L (G.left_loopless H) (G.pair_size H hn) (by omega) (b+1) A)
    (F.oracle R (G.right_loopless H) (G.pair_size H hn) (by omega) (b+1) A)
    (G.liveProfit H a) τ).map (G.restoreBoth H)

theorem both_guarantee [NeZero k] [NeZero l] {a : E → ℤ}
    (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ i, a i ≤ (A : ℤ)) :
    Restart.Guarantee (F.both G H hn hk hl hkl a b A) (DoublePacking.Optimal a) (N^b) := by
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let hN : Fintype.card (G.Live H) ≤ N := (G.live_card H).trans (by omega)
  let Q := L.pairSchedule R (G.left_loopless H) (G.right_loopless H) hN hk hl
  have h := L.verifyPair_guarantee R hk hl (Q.plan F)
    (F.oracle L (G.left_loopless H) (G.pair_size H hn) (by omega) (b+1) A)
    (F.oracle R (G.right_loopless H) (G.pair_size H hn) (by omega) (b+1) A)
    (G.liveProfit H a) hN hkl hb hA (G.liveProfit_le H ha)
  exact h.map (G.restoreBoth H) (G.restoreBoth_optimal H)

end GraphicMI.ScaledSolver
