module

public import GraphicMI.Intersection
public import GraphicMI.PriceRestore
public import GraphicMI.RoundPrice

/-!
# Theorem 1, price-split certificate and Remark 32

The extractor uses the original tape, the same round plan, and the state
immediately before the last round's exchange. It is defined on all tapes
and has the certificate property on every accepted tape.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A : ℕ}

section Plans

variable (P : ∀ w, (G.restrict (G.embed H)).NetworkPlan (H.restrict (G.embed H)) N w)
  (hn : Fintype.card E ≤ N)
  (a : E → ℤ) (τ : AlgorithmTape E N b A)

/-- The first integral price. The second is the original profit minus this price. -/
noncomputable def planPrice : E → ℤ := by
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  have hN := (G.live_card H).trans hn
  let ω : AlgorithmTape (G.Live H) N b A := (fun e => τ.1 e.val, τ.2)
  let d := RoundPlan.lastRawPrice P (init := (L.start, R.start)) (G.liveProfit H a)
    hN hN ⟨L.start_spanning, R.start_spanning⟩ ω
  exact G.extendPrice H a (PriceSplit.first (G.liveProfit H a) d)

omit [Fintype V] [Fintype W] in
theorem plan_price {I : Finset E}
    (h : G.preprocessed H (RoundPlan.attempt P
      ((G.restrict (G.embed H)).start, (H.restrict (G.embed H)).start)
      (G.liveProfit H a) b A) τ = some I) :
    PriceSplit G.Forest H.Forest a I (G.planPrice H P hn a τ)
      (fun e => a e - G.planPrice H P hn a τ e) := by
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  have hN := (G.live_card H).trans hn
  let ω : AlgorithmTape (G.Live H) N b A := (fun e => τ.1 e.val, τ.2)
  change (RoundPlan.attempt P (L.start, R.start) (G.liveProfit H a) b A ω).map
    (Finset.map (G.embed H)) = some I at h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := RoundPlan.lastRawPrice_spec P (init := (L.start, R.start))
    (G.liveProfit H a) hN hN ⟨L.start_spanning, R.start_spanning⟩ ω hF
  exact G.extendPrice_spec H a hs

omit [Fintype V] [Fintype W] in
theorem plan_unit_price (e : E) :
    G.planPrice H P hn (fun _ => 1) τ e = 0 ∨
      G.planPrice H P hn (fun _ => 1) τ e = 1 := by
  unfold planPrice extendPrice
  split
  · unfold PriceSplit.first liveProfit
    dsimp only
    omega
  · split <;> simp

end Plans

variable (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A)

noncomputable def intersectionPrice : E → ℤ :=
  G.planPrice H ((G.restrict (G.embed H)).plan (H.restrict (G.embed H))
    (G.left_loopless H) (G.right_loopless H) ((G.live_card H).trans hn)) hn a τ

theorem intersection_price {I : Finset E} (h : G.intersection H hn a b A τ = some I) :
    PriceSplit G.Forest H.Forest a I (G.intersectionPrice H hn a τ)
      (fun e => a e - G.intersectionPrice H hn a τ e) :=
  G.plan_price H _ hn a τ h

theorem unit_price (e : E) :
    G.intersectionPrice H hn (fun _ => 1) τ e = 0 ∨
      G.intersectionPrice H hn (fun _ => 1) τ e = 1 :=
  G.plan_unit_price H _ hn τ e

theorem intersection_rank {I : Finset E}
    (h : G.intersection H hn (fun _ => 1) b A τ = some I) :
    let S := Finset.univ.filter fun e => G.intersectionPrice H hn (fun _ => 1) τ e = 1
    I.card = G.rank S + H.rank (Finset.univ \ S) :=
  G.rank_certificate H (G.intersection_price H hn (fun _ => 1) τ h) (G.unit_price H hn τ)

end GraphicMI.LGraph
