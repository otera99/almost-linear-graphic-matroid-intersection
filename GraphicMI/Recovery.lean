module

public import GraphicMI.Drift
public import GraphicMI.Isolation
public import GraphicMI.Split
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Last-candidate recovery for two hereditary families

The finite sample space can be the random tapes for a trial with the perturbed
profits already fixed. No independence between the two states is needed.
The auxiliary objective for a label is used only in the proof.
-/

@[expose] public section

namespace GraphicMI

variable {Ω E : Type*} [Fintype Ω]

/-- Expectation of an integer-valued quantity over a finite distribution. -/
noncomputable def mean (μ : Ω → ℝ) (f : Ω → ℤ) : ℝ :=
  ∑ ω, μ ω * (f ω : ℝ)

private theorem mean_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f g : Ω → ℤ} (h : ∀ ω, f ω ≤ g ω) : mean μ f ≤ mean μ g := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (h ω)) (hμ ω)

private theorem mean_add (μ : Ω → ℝ) (f g : Ω → ℤ) :
    mean μ (fun ω => f ω + g ω) = mean μ f + mean μ g := by
  simp only [mean, Int.cast_add, mul_add, Finset.sum_add_distrib]

private theorem mean_const {μ : Ω → ℝ} (hμ : ∑ ω, μ ω = 1) (a : ℤ) :
    mean μ (fun _ => a) = (a : ℝ) := by
  rw [mean, ← Finset.sum_mul, hμ, one_mul]

private theorem mean_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f : Ω → ℤ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ mean μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (Int.cast_nonneg (h ω))

/-- The expected weight of a random set. -/
noncomputable def score (μ : Ω → ℝ) (u : E → ℤ) (S : Ω → Finset E) : ℝ :=
  mean μ fun ω => ∑ e ∈ S ω, u e

/-- Weighted form of the unconditional update inequality from Corollary 21. -/
def Update (μ : Ω → ℝ) (α : ℝ) (t : ℕ) (T F : ℕ → Ω → Finset E) : Prop :=
  ∀ u : E → ℤ, (∀ e, 0 ≤ u e) → ∀ s ≤ t,
    (1 - α) * score μ u (T s) + α * score μ u (F s) ≤ score μ u (T (s + 1))

variable [DecidableEq E]

/-- For fixed isolated profits, the final candidate misses the optimum with
probability at most |E| (1-α)^(t+1) w(I) / α. The rounds are indexed 0 to t.
Candidates need not be feasible. -/
theorem recovery [Fintype E] {P Q : Finset E → Prop}
    (hP : ∀ ⦃S T : Finset E⦄, S ⊆ T → P T → P S)
    (hQ : ∀ ⦃S T : Finset E⦄, S ⊆ T → Q T → Q S)
    (hsplit : WeightSplitting P Q)
    (w : E → ℤ) (I : Finset E) (hI : P I ∧ Q I)
    (hunique : ∀ J, P J ∧ Q J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (t : ℕ)
    (T₁ T₂ F : ℕ → Ω → Finset E)
    (hstates : ∀ s ≤ t + 1, ∀ ω, P (T₁ s ω) ∧ Q (T₂ s ω))
    (hcand : ∀ s ≤ t, ∀ ω J, P J ∧ Q J → (∑ e ∈ J, w e) ≤ ∑ e ∈ F s ω, w e)
    (h₁ : Update μ α t T₁ F) (h₂ : Update μ α t T₂ F) :
    α * mean μ (fun ω => if F t ω = I then 0 else 1) ≤
      (Fintype.card E : ℝ) * ((1 - α) ^ (t + 1) * ((∑ e ∈ I, w e : ℤ) : ℝ)) := by
  let err (e : E) (s : ℕ) := mean μ fun ω => mismatch I (F s ω) e
  have per_label (e : E) :
      α * err e t ≤ (1 - α) ^ (t + 1) * ((∑ x ∈ I, w x : ℤ) : ℝ) := by
    let r := tilt w I e
    let A := ∑ x ∈ I, r x
    obtain ⟨u, v, hu, hv, hdom, hup⟩ := nonnegative_split hP hQ hsplit r I
      (fun _ hp hq => tilt_optimal e (feasible := fun J => P J ∧ Q J) hunique ⟨hp, hq⟩)
    have upper (s : ℕ) (hs : s ≤ t + 1) :
        score μ u (T₁ s) + score μ v (T₂ s) ≤ (A : ℝ) := by
      rw [score, score, ← mean_add, ← mean_const hmass A]
      exact mean_mono hμ fun ω => hup _ _ (hstates s hs ω).1 (hstates s hs ω).2
    have lower (s : ℕ) (hs : s ≤ t) :
        (A : ℝ) + err e s ≤ score μ u (F s) + score μ v (F s) := by
      unfold err score
      rw [← mean_const hmass A, ← mean_add, ← mean_add]
      apply mean_mono hμ
      intro ω
      rw [← Finset.sum_add_distrib]
      exact (tilt_candidate e (hcand s hs ω I hI)).trans
        (Finset.sum_le_sum fun x _ => hdom x)
    have initial : 0 ≤ score μ u (T₁ 0) + score μ v (T₂ 0) :=
      add_nonneg (mean_nonneg hμ fun _ => Finset.sum_nonneg fun x _ => hu x)
        (mean_nonneg hμ fun _ => Finset.sum_nonneg fun x _ => hv x)
    have drift := lastCandidate (fun s => score μ u (T₁ s)) (fun s => score μ v (T₂ s))
      (fun s => score μ u (F s)) (fun s => score μ v (F s)) (err e) A α t hα hα1 upper
      initial (fun _ _ => mean_nonneg hμ fun _ => mismatch_nonneg _ _ _) lower
      (h₁ u hu) (h₂ v hv)
    exact drift.trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (sum_tilt_self_le w I e))
      (pow_nonneg (sub_nonneg.mpr hα1) _))
  have union_bound : mean μ (fun ω => if F t ω = I then 0 else 1) ≤ ∑ e, err e t := by
    calc
      _ ≤ mean μ (fun ω => ∑ e, mismatch I (F t ω) e) := by
        apply mean_mono hμ
        intro ω
        split
        · exact Finset.sum_nonneg fun e _ => mismatch_nonneg _ _ e
        · exact one_le_sum_mismatch ‹F t ω ≠ I›
      _ = _ := by
        simp only [mean, err, Int.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left union_bound hα.le).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun e _ => per_label e)

end GraphicMI
