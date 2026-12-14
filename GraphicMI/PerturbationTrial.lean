module

public import GraphicMI.Perturbation
public import GraphicMI.Recovery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A full trial with random perturbations

The outer draw ξ is uniform. For every ξ, the inner tape has distribution
μ ξ, which can be different for different draws. The number of rounds,
the profit bound, and the initial states can also depend on ξ.
-/

@[expose] public section

namespace GraphicMI

variable {E Ω : Type*} {N R b : ℕ}

/-- The trial fails to return the unique perturbed optimum. This includes
all tapes on which a tie occurs, even if verification succeeds. -/
noncomputable def miss (P : Finset E → Prop) (w : E → ℤ) (I : Finset E) : ℤ := by
  classical
  exact if P I ∧ ∀ J, P J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e then 0 else 1

theorem miss_eq_zero_iff {P : Finset E → Prop} {w : E → ℤ} {I : Finset E} :
    miss P w I = 0 ↔ P I ∧ ∀ J, P J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e := by
  classical
  simp [miss]

theorem miss_le_one (P : Finset E → Prop) (w : E → ℤ) (I : Finset E) :
    miss P w I ≤ 1 := by
  unfold miss
  split <;> decide

/-- A sufficient round count using natural logarithms. -/
theorem contraction_bound {X α : ℝ} {r : ℕ} (hX : 0 < X) (ha : 0 < α) (ha1 : α ≤ 1)
    (hr : Real.log (X / α) ≤ α * r) : X * (1 - α) ^ r ≤ α := by
  have hle : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ha1) hle r
  rw [← Real.exp_nat_mul] at hpow
  rw [mul_comm, ← le_div_iff₀ hX]
  refine hpow.trans ?_
  rw [← Real.exp_log (div_pos ha hX), Real.exp_le_exp, Real.log_div ha.ne' hX.ne']
  rw [Real.log_div hX.ne' ha.ne'] at hr
  linarith

variable [Fintype E] [DecidableEq E]

/-- At most half the error budget is spent on non-isolated perturbations. -/
theorem bad_count (P : Finset E → Prop) (hP : ∃ I, P I) (a : E → ℤ)
    (hN : Fintype.card E ≤ N) (hpos : 0 < N) (hR : 2 * N ^ (b + 1) ≤ R) :
    (badPerturbations P a N R).card * (2 * N ^ b) ≤ Fintype.card (E → Fin R) := by
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (badPerturbations P a N R).card * (2 * N ^ (b + 1)) := by
      rw [pow_succ, mul_assoc, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hR
    _ ≤ _ := isolation_bound P hP a N R
    _ ≤ _ := Nat.mul_le_mul_right _ hN
    _ = _ := Nat.mul_comm _ _

/-- Average a conditional failure probability over the uniform outer
draw. The two error contributions are bounded separately. -/
theorem average_failure_bound {P : Finset E → Prop} (hP : ∃ I, P I)
    (a : E → ℤ) (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (hR : 2 * N ^ (b + 1) ≤ R)
    (loss : (E → Fin R) → ℝ) (hle : ∀ ξ, loss ξ ≤ 1)
    (hiso : ∀ ξ, Isolated P (perturb a N ξ) → 2 * (N : ℝ) ^ b * loss ξ ≤ 1) :
    (∑ ξ, loss ξ) / (Fintype.card (E → Fin R) : ℝ) ≤ 1 / (N : ℝ) ^ b := by
  classical
  let B := badPerturbations P a N R
  have count : (B.card : ℝ) * (2 * (N : ℝ) ^ b) ≤ Fintype.card (E → Fin R) := by
    exact_mod_cast bad_count P hP a hN hpos hR
  have total : 2 * (N : ℝ) ^ b * (∑ ξ, loss ξ) ≤
      (B.card : ℝ) * (2 * (N : ℝ) ^ b) + Fintype.card (E → Fin R) := by
    calc
      _ = ∑ ξ, 2 * (N : ℝ) ^ b * loss ξ := Finset.mul_sum _ _ _
      _ ≤ ∑ ξ : E → Fin R, ((if ξ ∈ B then 2 * (N : ℝ) ^ b else 0) + 1) := by
        apply Finset.sum_le_sum
        intro ξ _
        by_cases h : ξ ∈ B
        · simp only [h, ↓reduceIte]
          exact (mul_le_of_le_one_right (by positivity) (hle ξ)).trans
            (le_add_of_nonneg_right zero_le_one)
        · have good : Isolated P (perturb a N ξ) := by
            by_contra hn
            exact h (mem_badPerturbations.mpr hn)
          simpa only [h, ↓reduceIte, zero_add] using hiso ξ good
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
        simp [nsmul_eq_mul]
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  let _ : Nonempty (E → Fin R) := ⟨fun _ => ⟨0, hr⟩⟩
  have hc : 0 < (Fintype.card (E → Fin R) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hc (by positivity)]
  linarith

omit [DecidableEq E] in
private theorem conditional_failure_bound {α U L W : ℝ} {r : ℕ}
    (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (ha : 0 < α) (ha1 : α ≤ 1) (hU : 0 < U) (hW : W ≤ U)
    (hr : Real.log (2 * (N : ℝ) ^ (b + 1) * U / α) ≤ α * r)
    (hrec : α * L ≤ (Fintype.card E : ℝ) * ((1 - α) ^ r * W)) :
    2 * (N : ℝ) ^ b * L ≤ 1 := by
  have hq : 0 ≤ (1 - α) ^ r := pow_nonneg (sub_nonneg.mpr ha1) _
  have hcast : (Fintype.card E : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := hrec.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hW hq) (Nat.cast_nonneg _))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hcast (mul_nonneg hq hU.le))
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = 2 * (N : ℝ) ^ b * (α * L) := by ring
    _ ≤ 2 * (N : ℝ) ^ b * (N * ((1 - α) ^ r * U)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (2 * (N : ℝ) ^ (b + 1) * U) * (1 - α) ^ r := by ring
    _ ≤ α := contraction_bound (by positivity) ha ha1 hr
    _ = _ := (mul_one _).symm

variable [Fintype Ω]

/-- Combine the counting argument with any fixed-profit last-candidate
bound. The last-round index t and upper bound U may depend on ξ. -/
theorem trial_of_recovery {P : Finset E → Prop} (hex : ∃ I, P I)
    (a : E → ℤ) (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (hR : 2 * N ^ (b + 1) ≤ R)
    (μ : (E → Fin R) → Ω → ℝ) (hμ : ∀ ξ ω, 0 ≤ μ ξ ω) (hmass : ∀ ξ, ∑ ω, μ ξ ω = 1)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (t : (E → Fin R) → ℕ) (U : (E → Fin R) → ℝ) (hU : ∀ ξ, 0 < U ξ)
    (hbound : ∀ ξ I, P I → ((∑ e ∈ I, perturb a N ξ e : ℤ) : ℝ) ≤ U ξ)
    (ht : ∀ ξ, Real.log (2 * (N : ℝ) ^ (b + 1) * U ξ / α) ≤
      α * ((t ξ + 1 : ℕ) : ℝ))
    (final : (E → Fin R) → Ω → Finset E)
    (hrec : ∀ ξ I, P I →
      (∀ J, P J → J ≠ I → (∑ e ∈ J, perturb a N ξ e) < ∑ e ∈ I, perturb a N ξ e) →
      α * mean (μ ξ) (fun ω => if final ξ ω = I then 0 else 1) ≤
        (Fintype.card E : ℝ) * ((1 - α) ^ (t ξ + 1) * ((∑ e ∈ I, perturb a N ξ e : ℤ) : ℝ))) :
    (∑ ξ, mean (μ ξ) (fun ω => miss P (perturb a N ξ) (final ξ ω))) /
      (Fintype.card (E → Fin R) : ℝ) ≤ 1 / (N : ℝ) ^ b := by
  refine average_failure_bound hex a hN hpos hR _ ?_ ?_
  · intro ξ
    unfold mean
    refine le_trans ?_ (hmass ξ).le
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_of_le_one_right (hμ ξ ω)
    exact_mod_cast miss_le_one P (perturb a N ξ) (final ξ ω)
  · rintro ξ ⟨I, hI, hmax⟩
    apply le_trans _ (conditional_failure_bound hN hpos ha ha1 (hU ξ)
      (hbound ξ I hI) (ht ξ) (hrec ξ I hI hmax))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hμ ξ ω)
    apply Int.cast_le.mpr
    change miss P (perturb a N ξ) (final ξ ω) ≤ if final ξ ω = I then 0 else 1
    split
    · rename_i hw
      rw [hw]
      exact (miss_eq_zero_iff.mpr ⟨hI, hmax⟩).le
    · exact miss_le_one _ _ _

/-- Lemma 10(ii) for the two-family recovery theorem. The last round is
indexed by t ξ, hence t ξ + 1 rounds in total. The only probabilistic
hypothesis about a fixed draw ξ is the weighted drift of the two states. -/
theorem trial_failure_bound {P Q : Finset E → Prop}
    (hP : ∀ ⦃S T : Finset E⦄, S ⊆ T → P T → P S)
    (hQ : ∀ ⦃S T : Finset E⦄, S ⊆ T → Q T → Q S)
    (hsplit : WeightSplitting P Q) (hex : ∃ I, P I ∧ Q I)
    (a : E → ℤ) (hN : Fintype.card E ≤ N) (hpos : 0 < N)
    (hR : 2 * N ^ (b + 1) ≤ R)
    (μ : (E → Fin R) → Ω → ℝ) (hμ : ∀ ξ ω, 0 ≤ μ ξ ω) (hmass : ∀ ξ, ∑ ω, μ ξ ω = 1)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (t : (E → Fin R) → ℕ) (U : (E → Fin R) → ℝ) (hU : ∀ ξ, 0 < U ξ)
    (hbound : ∀ ξ I, P I ∧ Q I → ((∑ e ∈ I, perturb a N ξ e : ℤ) : ℝ) ≤ U ξ)
    (ht : ∀ ξ, Real.log (2 * (N : ℝ) ^ (b + 1) * U ξ / α) ≤
      α * ((t ξ + 1 : ℕ) : ℝ))
    (T₁ T₂ F : (E → Fin R) → ℕ → Ω → Finset E)
    (hstates : ∀ ξ s, s ≤ t ξ + 1 → ∀ ω, P (T₁ ξ s ω) ∧ Q (T₂ ξ s ω))
    (hcand : ∀ ξ s, s ≤ t ξ → ∀ ω J, P J ∧ Q J →
      (∑ e ∈ J, perturb a N ξ e) ≤ ∑ e ∈ F ξ s ω, perturb a N ξ e)
    (h₁ : ∀ ξ, Update (μ ξ) α (t ξ) (T₁ ξ) (F ξ))
    (h₂ : ∀ ξ, Update (μ ξ) α (t ξ) (T₂ ξ) (F ξ)) :
    (∑ ξ, mean (μ ξ) (fun ω => miss (fun S => P S ∧ Q S)
      (perturb a N ξ) (F ξ (t ξ) ω))) / (Fintype.card (E → Fin R) : ℝ)
        ≤ 1 / (N : ℝ) ^ b := by
  refine trial_of_recovery (P := fun S => P S ∧ Q S) hex a hN hpos hR μ hμ hmass
    α ha ha1 t U hU hbound ht (fun ξ => F ξ (t ξ)) ?_
  intro ξ I hI hmax
  exact recovery hP hQ hsplit (perturb a N ξ) I hI hmax
    (μ ξ) (hμ ξ) (hmass ξ) α ha ha1 (t ξ) (T₁ ξ) (T₂ ξ) (F ξ)
    (hstates ξ) (hcand ξ) (h₁ ξ) (h₂ ξ)

end GraphicMI
