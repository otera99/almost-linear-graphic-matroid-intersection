module

public import GraphicMI.CouplingPrice
public import GraphicMI.RoundAlgorithm

/-! Extracting prices from exactly the round preceding the last update. -/

@[expose] public section

namespace GraphicMI.RoundPlan

variable {V W E : Type*} [Fintype E] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {N M b A : ℕ}
  (P : ∀ w : E → ℤ, RoundPlan G H (classBudget N) M w)
  {init : Finset E × Finset E} (a : E → ℤ)
  (hN : Fintype.card E ≤ N) (hM : Fintype.card E ≤ M)
  (hinit : G.SpanningForest init.1 ∧ H.SpanningForest init.2)
  (τ : AlgorithmTape E N b A)

noncomputable def lastRawPrice : E → ℤ := by
  let D := P (perturb a N τ.1)
  let s := trialRounds N b A - 1
  have hs := (D.spec (classBudget_pos N) hM).invariant hinit s τ.2
  exact Coupling.rawPrice (D.left _ hs.1).net (D.right _ hs.2).net a
    (D.flow _ _ hs.1 hs.2) hM hN τ.1 (D.optimal _ _ hs.1 hs.2)

theorem lastRawPrice_spec {F : Finset E} (h : attempt P init a b A τ = some F) :
    PriceSplit G.Forest H.Forest a F
      (PriceSplit.first a (lastRawPrice P a hN hM hinit τ))
      (PriceSplit.second a (lastRawPrice P a hN hM hinit τ)) := by
  classical
  let D := P (perturb a N τ.1)
  let s := trialRounds N b A - 1
  have hs := (D.spec (classBudget_pos N) hM).invariant hinit s τ.2
  have hf : Coupling.selected (D.flow _ _ hs.1 hs.2) = F := by
    rw [← D.candidate_eq (classBudget_pos N) hs.1 hs.2]
    unfold attempt algorithmAttempt at h
    dsimp only at h
    split at h
    · exact Option.some.inj h
    · contradiction
  have hok := attempt_exact P hN hM hinit τ h
  rw [← hf] at hok ⊢
  exact Coupling.rawPrice_spec (D.left _ hs.1).net (D.right _ hs.2).net a
    (D.flow _ _ hs.1 hs.2) hM hN τ.1 (D.optimal _ _ hs.1 hs.2)
    hok.1 hok.2.1 (fun _ _ h hF => hF.mono h) (fun _ _ h hF => hF.mono h)
    (D.left _ hs.1).routes (D.right _ hs.2).routes

end GraphicMI.RoundPlan
