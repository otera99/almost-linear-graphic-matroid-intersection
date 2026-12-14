module

public import GraphicMI.Ram.PriceOrderBudget
public import GraphicMI.Ram.ReductionTrial

/-! Extract the certificate from the actual final table dispatch. -/

@[expose] public section

namespace GraphicMI.LGraph.Policy

set_option synthInstance.maxSize 8192

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] {N b A : ℕ}
    {G : LGraph V E} {H : LGraph W E} {X Y : Finset E}
    (p : Policy G H N) (hn : Fintype.card E ≤ N)
    (hx : G.SpanningForest X) (hy : H.SpanningForest Y)
    (a : E → ℤ) (τ : AlgorithmTape E N b A)

noncomputable def lastJoint :=
  let w := perturb a N τ.1
  let i := trialRounds N b A - 1
  have h := (spec p hn w).invariant (init := (X,Y)) ⟨hx,hy⟩ i τ.2
  p w _ _ h.1 h.2

noncomputable def lastRawPrice : E → ℤ :=
  let z := lastJoint p hn hx hy a τ
  Coupling.rawPrice (z.L.shape.gates.network 1 N) (z.R.shape.gates.network 1 N)
    a z.flow hn hn τ.1 z.optimum

theorem selected {F : Finset E} (h : attempt p X Y a b A τ = some F) :
    Coupling.selected (lastJoint p hn hx hy a τ).flow = F := by
  classical
  let w := perturb a N τ.1
  let i := trialRounds N b A - 1
  have hi := (spec p hn w).invariant (init := (X,Y)) ⟨hx,hy⟩ i τ.2
  have he : step p w (trialLeft (step p w) (X,Y) i τ.2)
      (trialRight (step p w) (X,Y) i τ.2) = (lastJoint p hn hx hy a τ).round := by
    rw [step,dite_eq_left hi]
    rfl
  change (lastJoint p hn hx hy a τ).round.candidate = F
  rw [← he]
  unfold attempt algorithmAttempt at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · contradiction

theorem lastRawPrice_spec {F : Finset E} (h : attempt p X Y a b A τ = some F)
    (hg : G.Forest F) (hh : H.Forest F) :
    PriceSplit G.Forest H.Forest a F
      (PriceSplit.first a (lastRawPrice p hn hx hy a τ))
      (PriceSplit.second a (lastRawPrice p hn hx hy a τ)) := by
  let z := lastJoint p hn hx hy a τ
  rw [← selected p hn hx hy a τ h] at hg hh ⊢
  exact Coupling.rawPrice_spec (z.L.shape.gates.network 1 N) (z.R.shape.gates.network 1 N)
    a z.flow hn hn τ.1 z.optimum hg hh (fun _ _ h hF => hF.mono h)
    (fun _ _ h hF => hF.mono h)
    (fun J hJ => z.L.shape.realization.route_forest (J.card_le_univ.trans hn) hJ)
    (fun J hJ => z.R.shape.realization.route_forest (J.card_le_univ.trans hn) hJ)

noncomputable def certified (b A : ℕ) (τ : AlgorithmTape E N b A) : Option (Certified E) :=
  let d := lastRawPrice p hn hx hy a τ
  (attempt p X Y a b A τ).map fun F => ⟨F,PriceSplit.first a d,PriceSplit.second a d⟩

theorem certified_guarantee (hN : 2 ≤ N) (hb : 0 < b) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (certified p hn hx hy a b A) (Certified.Valid G H a) (N^b) := by
  unfold certified
  refine (guarantee p hn hN hb hx hy ha).attach (Q := Certified.Valid G H a)
    (hN.trans (Nat.le_pow hb))
    (fun τ F => ⟨F, PriceSplit.first a (lastRawPrice p hn hx hy a τ),
      PriceSplit.second a (lastRawPrice p hn hx hy a τ)⟩) ?_
  exact fun τ _ h ho => ⟨ho,lastRawPrice_spec p hn hx hy a τ h ho.1 ho.2.1⟩

end GraphicMI.LGraph.Policy
