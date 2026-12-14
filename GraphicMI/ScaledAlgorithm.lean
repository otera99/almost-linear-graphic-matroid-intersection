module

public import GraphicMI.ScaledTrial
public import GraphicMI.Restart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation and restart for scaled trials

Use the step 1/(2K) to set the horizon. The count of missed optima
includes ties after perturbation. Exact testing of the legal predicate
is used here for the mathematical restart theorem.
-/

@[expose] public section

namespace GraphicMI

def scaledRounds (N b A : ℕ) :=
  roundBudget N b (2 * classBudget N) (profitBudget N (perturbRange N b) A)

def scaledAlphabet (k l N : ℕ) :=
  (2 * k * classBudget N) * (2 * l * classBudget N)

theorem scaledAlphabet_pos {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (N : ℕ) :
    0 < scaledAlphabet k l N :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk) (classBudget_pos _))
    (Nat.mul_pos (Nat.mul_pos (by decide) hl) (classBudget_pos _))

instance scaledAlphabet_neZero (k l N : ℕ) [NeZero k] [NeZero l] :
    NeZero (scaledAlphabet k l N) :=
  ⟨(scaledAlphabet_pos (Nat.pos_of_ne_zero (NeZero.ne _))
    (Nat.pos_of_ne_zero (NeZero.ne _)) N).ne'⟩

noncomputable def scaledStep (N : ℕ) := 1 / ((2 * classBudget N : ℕ) : ℝ)

abbrev ScaledInput (X : Type*) (m N b A : ℕ) :=
  (X → Fin (perturbRange N b)) × ScaledTape (scaledRounds N b A - 1) m

instance scaledInput_nonempty (X : Type*) (m N b A : ℕ) [NeZero m] :
    Nonempty (ScaledInput X m N b A) :=
  ⟨fun _ => ⟨0, Nat.pow_pos (by decide)⟩, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩

namespace ScaledPlan

variable {E X S : Type*} [DecidableEq E] {k l m N b A : ℕ}
  {P : ScaledModel E X k l} (plan : ∀ w, ScaledPlan P S w (scaledStep N) m) (a : X → ℤ)

noncomputable def run (b A : ℕ) (τ : ScaledInput X m N b A) :=
  (plan (perturb a N τ.1)).result (scaledRounds N b A - 1) τ.2

theorem valid (τ : ScaledInput X m N b A) :
    P.valid (run plan a b A τ) := ((plan _).upper _).1

variable [Fintype X]

theorem dominates (hN : Fintype.card X ≤ N) (τ : ScaledInput X m N b A) (J : Finset X)
    (hJ : P.legal J) : (∑ e ∈ J, a e) ≤ ∑ e ∈ run plan a b A τ, a e := by
  apply optimal_of_perturb a hN τ.1
  exact ((plan (perturb a N τ.1)).upper _).2 J hJ

variable [DecidableEq X]

private theorem product_mean {ι Ω : Type*} [Fintype ι] [Fintype Ω] (f : ι × Ω → ℤ) :
    (∑ τ, (f τ : ℝ)) / (Fintype.card (ι × Ω) : ℝ) =
    (∑ ξ, mean (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) (fun ω => f (ξ, ω))) /
      (Fintype.card ι : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [mean, ← Finset.mul_sum, div_eq_mul_inv, mul_inv]
  ring

/-- Probability of not producing the unique perturbed maximizer in the
last round, averaged over perturbations and all update draws. -/
theorem miss_bound [Fintype E] (hm : 0 < m) (hN : Fintype.card X ≤ N) (hn : 0 < N)
    (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (∑ τ : ScaledInput X m N b A, (miss P.legal (perturb a N τ.1)
      (run plan a b A τ) : ℝ)) /
      (Fintype.card (ScaledInput X m N b A) : ℝ) ≤ 1 / (N : ℝ) ^ b := by
  let t := scaledRounds N b A - 1
  let U := profitBudget N (perturbRange N b) A
  have hk : 0 < 2 * classBudget N := Nat.mul_pos (by decide) (classBudget_pos _)
  have hu : 0 < U := profitBudget_pos _ _ _
  have ha : 0 < scaledStep N := div_pos zero_lt_one (Nat.cast_pos.mpr hk)
  have ha1 : scaledStep N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast hk)
  rw [product_mean]
  refine trial_of_recovery P.nonempty a hN hn (perturbRange_lower N b)
    (fun _ _ => 1 / (Fintype.card (ScaledTape t m) : ℝ))
    (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun _ => tape_mass t hm) (scaledStep N) ha ha1
    (fun _ => t) (fun _ => (U : ℝ)) (fun _ => Nat.cast_pos.mpr hu) ?_
    (fun _ => roundBudget_sufficient hn hk hu b)
    (fun ξ ω => run plan a b A (ξ, ω)) ?_
  · intro ξ I _
    exact_mod_cast profitBudget_bound hN a hA ξ I
  · intro ξ I hI hmax
    exact (plan (perturb a N ξ)).recovery hm ha ha1 t I hI hmax

noncomputable def attempt (b A : ℕ) (τ : ScaledInput X m N b A) : Option (Finset X) := by
  classical
  exact if P.legal (run plan a b A τ) then some (run plan a b A τ) else none

omit [DecidableEq X] in
theorem exact (hN : Fintype.card X ≤ N) (τ : ScaledInput X m N b A) {I : Finset X}
    (h : attempt plan a b A τ = some I) :
    P.legal I ∧ ∀ J, P.legal J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e := by
  unfold attempt at h
  split at h
  · cases Option.some.inj h
    exact ⟨‹_›, dominates plan a hN τ⟩
  · contradiction

variable [Fintype E] [NeZero m]

theorem rejections (hN : Fintype.card X ≤ N) (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ))
    (b : ℕ) :
    (Finset.univ.filter (fun τ => attempt plan a b A τ = none)).card * N ^ b ≤
      Fintype.card (ScaledInput X m N b A) := by
  let loss := fun τ : ScaledInput X m N b A => miss P.legal (perturb a N τ.1) (run plan a b A τ)
  have hl : ((Finset.univ.filter (fun τ => attempt plan a b A τ = none)).card : ℝ) ≤
      ∑ τ, (loss τ : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro τ _
    classical
    by_cases h : P.legal (run plan a b A τ)
    · simp [attempt, h]
      unfold loss miss
      split <;> simp
    · simp [loss, attempt, h, miss]
  have p := miss_bound plan a (Nat.pos_of_ne_zero (NeZero.ne _)) hN hn hA b
  have hcard : 0 < (Fintype.card (ScaledInput X m N b A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : 0 < (N : ℝ) ^ b := by positivity
  rw [div_le_div_iff₀ hcard hpow, one_mul] at p
  exact_mod_cast (mul_le_mul_of_nonneg_right hl hpow.le).trans p

theorem guarantee (hN : Fintype.card X ≤ N) (hn : 2 ≤ N) (hb : 0 < b)
    (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (attempt plan a b A)
      (fun I => P.legal I ∧ ∀ J, P.legal J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e) (N ^ b) :=
  Restart.guarantee _ _ (hn.trans (Nat.le_pow hb)) (fun τ _ h => exact plan a hN τ h)
    (rejections plan a hN (by omega) hA b)

end ScaledPlan
end GraphicMI
