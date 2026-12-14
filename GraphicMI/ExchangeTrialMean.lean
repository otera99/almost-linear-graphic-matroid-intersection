module

public import GraphicMI.Exchange
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging over a fresh entry of a finite random tape

Replacing a tape entry by a fresh symbol is measure-preserving under the
uniform law. Swapping that entry with an extra symbol proves the identity
without conditioning on histories.
-/

@[expose] public section

namespace GraphicMI

variable {ι E : Type*} [DecidableEq ι] {K : ℕ}

private def swapSymbol (i : ι) : ((ι → Fin K) × Fin K) ≃ ((ι → Fin K) × Fin K) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨ω, j⟩; simp
  right_inv := by rintro ⟨ω, j⟩; simp

variable [Fintype ι]

theorem mean_overwrite (hK : 0 < K) (p : ℝ) (i : ι) (g : (ι → Fin K) → ℤ) :
    (∑ ω, p * mean (fun _ : Fin K => 1 / (K : ℝ))
      (fun j => g (Function.update ω i j))) = mean (fun _ => p) g := by
  have hk : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  calc
    _ = ∑ a : (ι → Fin K) × Fin K,
        (p * (1 / (K : ℝ))) * (g (Function.update a.1 i a.2) : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ a : (ι → Fin K) × Fin K, (p * (1 / (K : ℝ))) * (g a.1 : ℝ) :=
      (swapSymbol (K := K) i).sum_comp (fun a => (p * (1 / (K : ℝ))) * (g a.1 : ℝ))
    _ = _ := by
      rw [Fintype.sum_prod_type, mean]
      apply Finset.sum_congr rfl
      intro ω _
      change (∑ _ : Fin K, (p * (1 / (K : ℝ))) * (g ω : ℝ)) = p * (g ω : ℝ)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

variable [DecidableEq E]

/-- The data of one side of a routed candidate, after decoding the flow. -/
structure ValidAssignment (T F : Finset E) (f : E → E) : Prop where
  outputs : F.image f ⊆ T
  fixes : ∀ e ∈ F, e ∈ T → f e = e
  inj : Set.InjOn f (F : Set E)

/-- Average (17) over all tapes. The equation for next states says how the
deterministic update responds to replacing the symbol used for this draw. -/
theorem exchange_marginal (hK : 0 < K) {p : ℝ} (hp : 0 ≤ p) (i : ι)
    (T F next : (ι → Fin K) → Finset E)
    (out : (ι → Fin K) → E → E) (tag : (ι → Fin K) → E → Fin K)
    (valid : ∀ ω, ValidAssignment (T ω) (F ω) (out ω))
    (hnext : ∀ ω j, next (Function.update ω i j) =
      exchanged (T ω) (exchangeClass (F ω) (tag ω) j) (out ω)) (x : E) :
    (1 - 1 / (K : ℝ)) * mean (fun _ => p) (fun ω => edgeIndicator (T ω) x) +
      (1 / (K : ℝ)) * mean (fun _ => p) (fun ω => edgeIndicator (F ω) x) ≤
      mean (fun _ => p) (fun ω => edgeIndicator (next ω) x) := by
  rw [← mean_overwrite hK p i (fun ω => edgeIndicator (next ω) x)]
  rw [mean, mean, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have h := valid ω
  calc
    _ = p * ((1 - 1 / (K : ℝ)) * (edgeIndicator (T ω) x : ℝ) +
        (1 / (K : ℝ)) * (edgeIndicator (F ω) x : ℝ)) := by ring
    _ ≤ _ := by
      simp only [hnext]
      exact mul_le_mul_of_nonneg_left
        (exchange_drift hK h.outputs h.fixes h.inj (tag ω) x) hp

end GraphicMI
