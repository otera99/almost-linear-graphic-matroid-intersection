module

public import GraphicMI.PairBlocks

/-! The two partitions of Corollary 4 on the original common label set. -/

@[expose] public section

namespace GraphicMI.LGraph

variable {V W E : Type*} (G : LGraph V E) (H : LGraph W E) {k l N b A : ℕ}

def restoreBoth (B : (G.restrict (G.embed H)).DoublePacking (H.restrict (G.embed H)) k l) :
    G.DoublePacking H k l :=
  ⟨B.labels.map (G.embed H), B.left.map (G.embed H), B.right.map (G.embed H)⟩

theorem restoreBoth_optimal [DecidableEq E] {a : E → ℤ}
    (B : (G.restrict (G.embed H)).DoublePacking (H.restrict (G.embed H)) k l)
    (h : B.Optimal (G.liveProfit H a)) : (G.restoreBoth H B).Optimal a :=
  (G.commonPackingOptimum_live H k l a B.labels).mp h

variable [Fintype E] [DecidableEq V] [DecidableEq W]

theorem pair_size (hn : 2 * Fintype.card E ≤ N) :
    Fintype.card (G.Live H ⊕ G.Live H) ≤ N := by
  rw [Fintype.card_sum]
  have := G.live_card H
  omega

variable [DecidableEq E] [Fintype V] [Fintype W]

noncomputable def unionIntersection (hn : 2 * Fintype.card E ≤ N)
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l ≤ N) (a : E → ℤ) (b A : ℕ)
    (τ : PairInput (G.Live H) k l N b A) : Option (G.DoublePacking H k l) :=
  ((G.restrict (G.embed H)).pairAttempt (H.restrict (G.embed H))
    (G.left_loopless H) (G.right_loopless H) (G.pair_size H hn) hk hl (by omega) (G.liveProfit H a) b A τ).map
    (G.restoreBoth H)

variable (hn : 2 * Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l) (hkl : k + l ≤ N)
  {a : E → ℤ}

theorem unionIntersection_exact (τ : PairInput (G.Live H) k l N b A)
    {B : G.DoublePacking H k l} (h : G.unionIntersection H hn hk hl hkl a b A τ = some B) :
    B.Optimal a := by
  obtain ⟨C,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  exact G.restoreBoth_optimal H C ((G.restrict (G.embed H)).pairAttempt_exact
    (H.restrict (G.embed H)) (G.left_loopless H) (G.right_loopless H)
    (G.pair_size H hn) hk hl (by omega) τ hc)

theorem unionIntersection_guarantee [NeZero k] [NeZero l]
    (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.unionIntersection H hn hk hl hkl a b A)
      (DoublePacking.Optimal a) (N ^ b) := by
  have h := (G.restrict (G.embed H)).pairAttempt_guarantee (H.restrict (G.embed H))
    (G.left_loopless H) (G.right_loopless H) (G.pair_size H hn)
    hk hl (by omega) hkl hb hA (G.liveProfit_le H ha)
  exact h.map (G.restoreBoth H) (G.restoreBoth_optimal H)

end GraphicMI.LGraph
