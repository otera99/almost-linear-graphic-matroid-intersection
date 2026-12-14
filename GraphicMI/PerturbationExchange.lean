module

public import GraphicMI.PerturbationBudget
public import GraphicMI.ExchangeTrial
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 with a deterministic exchange oracle

The hypotheses describe a single round on every pair of states satisfying
the invariant S. They include no probabilistic assertions. Uniform choice
of a full tape gives fresh, independent random symbols across the trial.
-/

@[expose] public section

namespace GraphicMI

abbrev AlgorithmTape (E : Type*) (N b A : ℕ) :=
  (E → Fin (perturbRange N b)) × TrialTape (trialRounds N b A - 1) (classBudget N)

theorem algorithmTape_nonempty (E : Type*) (N b A : ℕ) : Nonempty (AlgorithmTape E N b A) :=
  ⟨fun _ => ⟨0, Nat.pow_pos (by decide)⟩, fun _ => ⟨0, classBudget_pos N⟩⟩

variable {E : Type*} [DecidableEq E] {N b A : ℕ}

/-- The final candidate before testing the two independence predicates. -/
def algorithmCandidate (a : E → ℤ) (N b A : ℕ)
    (step : (E → ℤ) → Finset E → Finset E → ExchangeRound E (classBudget N))
    (init : Finset E × Finset E) (τ : AlgorithmTape E N b A) : Finset E :=
  trialCandidate (step (perturb a N τ.1)) init (trialRounds N b A - 1) τ.2

/-- The verification in lines 9–12 of Algorithm 1. -/
def algorithmAttempt (P Q : Finset E → Prop) [DecidablePred P] [DecidablePred Q]
    (a : E → ℤ) (N b A : ℕ)
    (step : (E → ℤ) → Finset E → Finset E → ExchangeRound E (classBudget N))
    (init : Finset E × Finset E) (τ : AlgorithmTape E N b A) : Option (Finset E) :=
  let C := algorithmCandidate a N b A step init τ
  if P C ∧ Q C then some C else none

private theorem product_mean {ι Ω : Type*} [Fintype ι] [Fintype Ω] (f : ι × Ω → ℤ) :
    (∑ τ, (f τ : ℝ)) / (Fintype.card (ι × Ω) : ℝ) =
    (∑ ξ, mean (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) (fun ω => f (ξ, ω))) /
      (Fintype.card ι : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [mean, ← Finset.mul_sum, div_eq_mul_inv, mul_inv]
  ring

variable [Fintype E] {P Q : Finset E → Prop} {S : Finset E → Finset E → Prop}
  {a : E → ℤ} {step : (E → ℤ) → Finset E → Finset E → ExchangeRound E (classBudget N)}
  {init : Finset E × Finset E}

/-- Even a candidate failing verification dominates every common
independent set in the original objective. -/
theorem algorithm_dominates (hN : Fintype.card E ≤ N)
    (spec : ∀ ξ : E → Fin (perturbRange N b),
      ExchangeSpec P Q S (perturb a N ξ) (step (perturb a N ξ)))
    (h0 : S init.1 init.2) (τ : AlgorithmTape E N b A) (J : Finset E) (hJ : P J ∧ Q J) :
    (∑ e ∈ J, a e) ≤ ∑ e ∈ algorithmCandidate a N b A step init τ, a e := by
  apply optimal_of_perturb a hN τ.1
  exact (spec τ.1).upper _ _ ((spec τ.1).invariant h0 (trialRounds N b A - 1) τ.2) J hJ

/-- The probability of failing to produce the unique perturbed optimum
is at most N^(-b). All perturbation symbols and all K-way choices are
uniform, and the support has exactly the shape specified by AlgorithmTape. -/
theorem algorithm_miss_bound (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (hA : ∀ e, a e ≤ (A : ℤ))
    (spec : ∀ ξ : E → Fin (perturbRange N b),
      ExchangeSpec P Q S (perturb a N ξ) (step (perturb a N ξ)))
    (h0 : S init.1 init.2)
    (hP : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → P Y → P X)
    (hQ : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → Q Y → Q X)
    (hsplit : WeightSplitting P Q) :
    (∑ τ : AlgorithmTape E N b A, (miss (fun I => P I ∧ Q I) (perturb a N τ.1)
      (algorithmCandidate a N b A step init τ) : ℝ)) /
      (Fintype.card (AlgorithmTape E N b A) : ℝ) ≤ 1 / (N : ℝ) ^ b := by
  let t := trialRounds N b A - 1
  let K := classBudget N
  let U := profitBudget N (perturbRange N b) A
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (classBudget_pos N)
  have hu : 0 < U := profitBudget_pos _ _ _
  have hex : ∃ I, P I ∧ Q I := by
    obtain ⟨J, _, _, hp, hq, _⟩ := hsplit a
    exact ⟨J, hp, hq⟩
  rw [product_mean]
  refine trial_of_recovery (P := fun I => P I ∧ Q I) hex a hN hpos (perturbRange_lower N b)
    (fun _ _ => 1 / (Fintype.card (TrialTape t K) : ℝ))
    (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun _ => trialTape_mass t (classBudget_pos N)) (1 / (K : ℝ)) (by positivity)
    ((div_le_one hk).mpr (by exact_mod_cast classBudget_pos N))
    (fun _ => t) (fun _ => (U : ℝ)) (fun _ => Nat.cast_pos.mpr hu) ?_
    (fun _ => roundBudget_sufficient hpos (classBudget_pos N) hu b)
    (fun ξ ω => algorithmCandidate a N b A step init (ξ, ω)) ?_
  · intro ξ I _
    exact_mod_cast profitBudget_bound hN a hA ξ I
  · intro ξ I hI hunique
    exact exchange_trial_recovery t (classBudget_pos N) (spec ξ) h0 hP hQ hsplit I hI hunique

variable [DecidablePred P] [DecidablePred Q]

/-- No isolation hypothesis, upper bound on a, or condition on the
probability of the tape is needed for exactness of an accepted output. -/
theorem algorithm_exact (hN : Fintype.card E ≤ N)
    (spec : ∀ ξ : E → Fin (perturbRange N b),
      ExchangeSpec P Q S (perturb a N ξ) (step (perturb a N ξ)))
    (h0 : S init.1 init.2) (τ : AlgorithmTape E N b A) {I : Finset E}
    (h : algorithmAttempt P Q a N b A step init τ = some I) :
    P I ∧ Q I ∧ ∀ J, P J ∧ Q J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e := by
  unfold algorithmAttempt at h
  dsimp only at h
  split at h
  · rename_i ok
    have heq := Option.some.inj h
    subst I
    exact ⟨ok.1, ok.2, algorithm_dominates hN spec h0 τ⟩
  · contradiction

/-- Integer form of the rejection probability bound. It counts actual
rejected tapes, so an optimal but non-isolated answer need not be retried. -/
theorem algorithm_rejections (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (hA : ∀ e, a e ≤ (A : ℤ))
    (spec : ∀ ξ : E → Fin (perturbRange N b),
      ExchangeSpec P Q S (perturb a N ξ) (step (perturb a N ξ)))
    (h0 : S init.1 init.2)
    (hP : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → P Y → P X)
    (hQ : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → Q Y → Q X)
    (hsplit : WeightSplitting P Q) :
    (Finset.univ.filter (fun τ => algorithmAttempt P Q a N b A step init τ = none)).card *
      N ^ b ≤ Fintype.card (AlgorithmTape E N b A) := by
  let Ω := AlgorithmTape E N b A
  let reject := fun τ => algorithmAttempt P Q a N b A step init τ = none
  let loss := fun τ : Ω => miss (fun I => P I ∧ Q I) (perturb a N τ.1)
    (algorithmCandidate a N b A step init τ)
  have leloss : ((Finset.univ.filter reject).card : ℝ) ≤ ∑ τ, (loss τ : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro τ _
    classical
    by_cases ok : P (algorithmCandidate a N b A step init τ) ∧
        Q (algorithmCandidate a N b A step init τ)
    · simp [algorithmAttempt, ok]
      unfold loss miss
      split <;> simp
    · simp [algorithmAttempt, ok, loss, miss]
  have p := algorithm_miss_bound hN hpos hA spec h0 hP hQ hsplit
  have hcard : 0 < (Fintype.card Ω : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (algorithmTape_nonempty E N b A))
  have hpow : 0 < (N : ℝ) ^ b := by positivity
  rw [div_le_div_iff₀ hcard hpow, one_mul] at p
  exact_mod_cast (mul_le_mul_of_nonneg_right leloss hpow.le).trans p

end GraphicMI
