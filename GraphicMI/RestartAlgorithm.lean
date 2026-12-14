module

public import GraphicMI.PerturbationExchange
public import GraphicMI.Restart

/-!
# Algorithm 1 with independent restarts

The inverse failure target is `N ^ b`. Each sample contains all
perturbations and all round choices of a complete trial.
-/

@[expose] public section

namespace GraphicMI

attribute [instance] algorithmTape_nonempty

variable {E : Type*} [DecidableEq E] [Fintype E] {N b A : ℕ}
  {P Q : Finset E → Prop} [DecidablePred P] [DecidablePred Q]
  {S : Finset E → Finset E → Prop}
  {a : E → ℤ} {step : (E → ℤ) → Finset E → Finset E → ExchangeRound E (classBudget N)}
  {init : Finset E × Finset E}

/-- Almost sure termination, exactness on *all* terminating tapes, the
geometric tail, and bounds on the expected number of attempts and the
total cost. The per-attempt cost need not be deterministic. -/
theorem algorithm_restart (hN : Fintype.card E ≤ N) (hsize : 2 ≤ N) (hb : 0 < b)
    (hA : ∀ e, a e ≤ (A : ℤ))
    (spec : ∀ ξ : E → Fin (perturbRange N b),
      ExchangeSpec P Q S (perturb a N ξ) (step (perturb a N ξ)))
    (h0 : S init.1 init.2)
    (hP : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → P Y → P X)
    (hQ : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → Q Y → Q X)
    (hsplit : WeightSplitting P Q) :
    Restart.Guarantee (algorithmAttempt P Q a N b A step init)
      (fun I => P I ∧ Q I ∧ ∀ J, P J ∧ Q J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e) (N ^ b) :=
  Restart.guarantee _ _ (hsize.trans (Nat.le_pow hb))
    (fun τ _ h => algorithm_exact hN spec h0 τ h)
    (algorithm_rejections hN (by omega) hA spec h0 hP hQ hsplit)

end GraphicMI
