module

public import GraphicMI.ExchangeTrialMean
import Mathlib.Tactic.FieldSimp

/-!
# Finite random tapes for Algorithm 1

A trial with fixed profits and t + 1 rounds has two fresh class choices per
round. Its relaxation solver is deterministic given the two current states.
The stronger invariant S can record that the states are spanning forests,
while P and Q include every forest on the corresponding sides.
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} {K t : ℕ}

/-- A common candidate and the two output maps and class assignments
obtained by decoding this round's circulation. -/
structure ExchangeRound (E : Type*) (K : ℕ) where
  candidate : Finset E
  out₁ : E → E
  out₂ : E → E
  tag₁ : E → Fin K
  tag₂ : E → Fin K

abbrev TrialTape (t K : ℕ) := (Fin (t + 1) × Bool) → Fin K

variable [DecidableEq E]

def ExchangeRound.next₁ (r : ExchangeRound E K) (X : Finset E) (j : Fin K) : Finset E :=
  exchanged X (exchangeClass r.candidate r.tag₁ j) r.out₁

def ExchangeRound.next₂ (r : ExchangeRound E K) (Y : Finset E) (j : Fin K) : Finset E :=
  exchanged Y (exchangeClass r.candidate r.tag₂ j) r.out₂

/-- The deterministic hypotheses needed for a round. No expected-value
inequality, freshness or other probabilistic hypothesis is supplied. -/
structure ExchangeSpec (P Q : Finset E → Prop) (S : Finset E → Finset E → Prop)
    (w : E → ℤ) (step : Finset E → Finset E → ExchangeRound E K) : Prop where
  feasible : ∀ X Y, S X Y → P X ∧ Q Y
  upper : ∀ X Y, S X Y → ∀ J, P J ∧ Q J →
    (∑ e ∈ J, w e) ≤ ∑ e ∈ (step X Y).candidate, w e
  valid₁ : ∀ X Y, S X Y →
    ValidAssignment X (step X Y).candidate (step X Y).out₁
  valid₂ : ∀ X Y, S X Y →
    ValidAssignment Y (step X Y).candidate (step X Y).out₂
  preserve : ∀ X Y, S X Y → ∀ j₁ j₂,
    S ((step X Y).next₁ X j₁) ((step X Y).next₂ Y j₂)

section Trajectory

variable (step : Finset E → Finset E → ExchangeRound E K) (init : Finset E × Finset E)

/-- State before round s, held fixed once the tape is exhausted. -/
def trialState (ω : TrialTape t K) : ℕ → Finset E × Finset E
  | 0 => init
  | s + 1 =>
    let p := trialState ω s
    if h : s ≤ t then
      let r := step p.1 p.2
      (r.next₁ p.1 (ω (⟨s, Nat.lt_succ_of_le h⟩, false)),
        r.next₂ p.2 (ω (⟨s, Nat.lt_succ_of_le h⟩, true)))
    else p

def trialRound (s : ℕ) (ω : TrialTape t K) : ExchangeRound E K :=
  step (trialState step init ω s).1 (trialState step init ω s).2

def trialCandidate (s : ℕ) (ω : TrialTape t K) : Finset E :=
  (trialRound step init s ω).candidate

def trialLeft (s : ℕ) (ω : TrialTape t K) : Finset E := (trialState step init ω s).1

def trialRight (s : ℕ) (ω : TrialTape t K) : Finset E := (trialState step init ω s).2

/-- The state at the start of the round depends only on earlier tape entries. -/
theorem trialState_congr {ω ω' : TrialTape t K} (s : ℕ)
    (h : ∀ i : Fin (t + 1) × Bool, i.1.val < s → ω i = ω' i) :
    trialState step init ω s = trialState step init ω' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have prev := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    rw [trialState, trialState, prev]
    by_cases hs : s ≤ t
    · simp only [hs, ↓reduceDIte, h (⟨s, Nat.lt_succ_of_le hs⟩, false) (Nat.lt_succ_self s),
        h (⟨s, Nat.lt_succ_of_le hs⟩, true) (Nat.lt_succ_self s)]
    · simp [hs]

theorem trialState_fresh (s : ℕ) (hs : s ≤ t) (b : Bool)
    (ω : TrialTape t K) (j : Fin K) :
    trialState step init (Function.update ω (⟨s, Nat.lt_succ_of_le hs⟩, b) j) s =
      trialState step init ω s := by
  apply trialState_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  exact (lt_irrefl s) hi

theorem trialLeft_update (s : ℕ) (hs : s ≤ t) (ω : TrialTape t K) (j : Fin K) :
    trialLeft step init (s + 1) (Function.update ω (⟨s, Nat.lt_succ_of_le hs⟩, false) j) =
      (trialRound step init s ω).next₁ (trialLeft step init s ω) j := by
  unfold trialLeft trialRound
  rw [trialState, trialState_fresh step init s hs false ω j]
  simp only [hs, ↓reduceDIte, Function.update_self]

theorem trialRight_update (s : ℕ) (hs : s ≤ t) (ω : TrialTape t K) (j : Fin K) :
    trialRight step init (s + 1) (Function.update ω (⟨s, Nat.lt_succ_of_le hs⟩, true) j) =
      (trialRound step init s ω).next₂ (trialRight step init s ω) j := by
  unfold trialRight trialRound
  rw [trialState, trialState_fresh step init s hs true ω j]
  simp only [hs, ↓reduceDIte, Function.update_self]

end Trajectory

variable {P Q : Finset E → Prop} {S : Finset E → Finset E → Prop}
  {w : E → ℤ} {step : Finset E → Finset E → ExchangeRound E K} {init : Finset E × Finset E}

theorem ExchangeSpec.invariant (spec : ExchangeSpec P Q S w step) (h0 : S init.1 init.2)
    (s : ℕ) (ω : TrialTape t K) :
    S (trialLeft step init s ω) (trialRight step init s ω) := by
  unfold trialLeft trialRight
  induction s with
  | zero => exact h0
  | succ s ih =>
    rw [trialState]
    by_cases hs : s ≤ t
    · simp only [hs, ↓reduceDIte]
      exact spec.preserve _ _ ih _ _
    · simpa only [hs, ↓reduceDIte] using ih

theorem trialTape_mass (t : ℕ) (hK : 0 < K) :
    (∑ _ : TrialTape t K, 1 / (Fintype.card (TrialTape t K) : ℝ)) = 1 := by
  have hne : Nonempty (TrialTape t K) := ⟨fun _ => ⟨0, hK⟩⟩
  have hcard : (Fintype.card (TrialTape t K) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable [Fintype E]

/-- All four trajectory hypotheses of recovery follow from deterministic
properties of single rounds and uniform independent class choices. -/
theorem exchange_trial_properties (t : ℕ) (hK : 0 < K)
    (spec : ExchangeSpec P Q S w step) (h0 : S init.1 init.2) :
    (∀ s ≤ t + 1, ∀ ω : TrialTape t K,
      P (trialLeft step init s ω) ∧ Q (trialRight step init s ω)) ∧
    (∀ s ≤ t, ∀ (ω : TrialTape t K) J, P J ∧ Q J →
      (∑ e ∈ J, w e) ≤ ∑ e ∈ trialCandidate step init s ω, w e) ∧
    Update (fun _ : TrialTape t K => 1 / (Fintype.card (TrialTape t K) : ℝ))
      (1 / (K : ℝ)) t (trialLeft step init) (trialCandidate step init) ∧
    Update (fun _ : TrialTape t K => 1 / (Fintype.card (TrialTape t K) : ℝ))
      (1 / (K : ℝ)) t (trialRight step init) (trialCandidate step init) := by
  have hp : 0 ≤ 1 / (Fintype.card (TrialTape t K) : ℝ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  refine ⟨fun s _ ω => spec.feasible _ _ (spec.invariant h0 s ω),
    fun s _ ω => spec.upper _ _ (spec.invariant h0 s ω), ?_, ?_⟩
  · apply update_of_coordinatewise
    intro s hs x
    exact exchange_marginal hK hp (⟨s, Nat.lt_succ_of_le hs⟩, false)
      (trialLeft step init s) (trialCandidate step init s) (trialLeft step init (s + 1))
      (fun ω => (trialRound step init s ω).out₁) (fun ω => (trialRound step init s ω).tag₁)
      (fun ω => spec.valid₁ _ _ (spec.invariant h0 s ω))
      (trialLeft_update step init s hs) x
  · apply update_of_coordinatewise
    intro s hs x
    exact exchange_marginal hK hp (⟨s, Nat.lt_succ_of_le hs⟩, true)
      (trialRight step init s) (trialCandidate step init s) (trialRight step init (s + 1))
      (fun ω => (trialRound step init s ω).out₂) (fun ω => (trialRound step init s ω).tag₂)
      (fun ω => spec.valid₂ _ _ (spec.invariant h0 s ω))
      (trialRight_update step init s hs) x

/-- Algorithm 1, conditional on one fixed perturbation yielding a unique
optimum. The last round has index t. -/
theorem exchange_trial_recovery (t : ℕ) (hK : 0 < K)
    (spec : ExchangeSpec P Q S w step) (h0 : S init.1 init.2)
    (hP : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → P Y → P X)
    (hQ : ∀ ⦃X Y : Finset E⦄, X ⊆ Y → Q Y → Q X)
    (hsplit : WeightSplitting P Q) (I : Finset E) (hI : P I ∧ Q I)
    (hunique : ∀ J, P J ∧ Q J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e) :
    (1 / (K : ℝ)) * mean (fun _ : TrialTape t K => 1 / (Fintype.card (TrialTape t K) : ℝ))
      (fun ω => if trialCandidate step init t ω = I then 0 else 1) ≤
      (Fintype.card E : ℝ) * ((1 - 1 / (K : ℝ)) ^ (t + 1) * ((∑ e ∈ I, w e : ℤ) : ℝ)) := by
  obtain ⟨hstates, hcand, h₁, h₂⟩ := exchange_trial_properties t hK spec h0
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hα : 1 / (K : ℝ) ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hK)
  exact recovery hP hQ hsplit w I hI hunique _
    (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) (trialTape_mass t hK)
    _ (div_pos zero_lt_one hk) hα t _ _ _ hstates hcand h₁ h₂

end GraphicMI
