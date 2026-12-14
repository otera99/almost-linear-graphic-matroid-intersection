module

public import GraphicMI.Augmented
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Option

/-!
# Lemma 31, recovering potentials on the positive support

The support of any feasible transshipment reaches every vertex. For any
minimum-cost transshipment all supported arcs are tight, so accumulating
costs from the source along those arcs recovers the same integral prices.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
  (N : CostNetwork V A) {g : A ⊕ V → ℕ}

theorem support_induction (hg : N.augmented.Sends (supply V) g) (P : Option V → Prop)
    (hs : P none)
    (step : ∀ i, 0 < g i → P (N.augmented.tail i) → P (N.augmented.head i)) :
    ∀ v, P v := by
  classical
  let S := Finset.univ.filter (fun v => ¬ P v)
  have mem (v) : v ∈ S ↔ ¬ P v := by simp [S]
  intro v
  by_contra hv
  have hne : 0 < S.card := Finset.card_pos.mpr ⟨v, (mem v).mpr hv⟩
  have eq : (∑ x ∈ S, MaxFlow.balance N.augmented.tail N.augmented.head g x) = -(S.card : ℤ) := by
    have h (x) (hx : x ∈ S) : MaxFlow.balance N.augmented.tail N.augmented.head g x = -1 := by
      rw [hg.2]
      cases x with
      | none => exact ((mem none).mp hx hs).elim
      | some => rfl
    rw [Finset.sum_congr rfl h]
    simp
  rw [MaxFlow.balance_sum] at eq
  have : (0 : ℤ) ≤ -(S.card : ℤ) := by
    rw [← eq]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : g i = 0
    · simp [hi]
    have imp : N.augmented.head i ∈ S → N.augmented.tail i ∈ S := by
      rw [mem, mem]
      exact mt (step i (Nat.pos_of_ne_zero hi))
    by_cases he : N.augmented.head i ∈ S
    · simp [he, imp he]
    · simp only [he, ↓reduceIte, sub_zero]
      split <;> omega
  omega

private theorem weighted_balance {U B : Type*} [Fintype U] [Fintype B] [DecidableEq U]
    (D : CostNetwork U B) (f : B → ℕ) (p : U → ℤ) :
    (∑ a, D.reduced p a * f a) =
      D.value f + ∑ v, p v * MaxFlow.balance D.tail D.head f v := by
  simp only [MaxFlow.balance, Finset.mul_sum, value]
  rw [Finset.sum_comm (s := Finset.univ (α := U)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_sub, mul_ite, Finset.sum_sub_distrib, reduced, sub_mul, add_mul, add_sub_assoc]

def Reads (f : A ⊕ V → ℕ) (π : V → ℤ) : Prop :=
  ∀ i, 0 < f i →
    withSource π (N.augmented.head i) = withSource π (N.augmented.tail i) + N.augmented.cost i

theorem reads_unique (hg : N.augmented.Sends (supply V) g) {π ψ : V → ℤ}
    (hp : N.Reads g π) (hq : N.Reads g ψ) : π = ψ := by
  have eq := N.support_induction hg (fun v => withSource π v = withSource ψ v) rfl
    (fun i hi h => by rw [hp i hi, hq i hi, h])
  exact funext fun v => eq (some v)

variable (h : ∀ f, N.Circulation f → 0 ≤ N.value f)

/-- This choice is independent of the particular augmented optimum. -/
noncomputable def sourcePrices : V → ℤ :=
  Classical.choose (N.augmented_optimum_value h)

theorem sourcePrices_spec : N.Potential (N.sourcePrices h) :=
  (Classical.choose_spec (N.augmented_optimum_value h)).1

theorem reads_sourcePrices (hg : N.augmented.Best (supply V) g) :
    N.Reads g (N.sourcePrices h) := by
  let π := N.sourcePrices h
  obtain ⟨hπ, hneg, f, hf, he⟩ := Classical.choose_spec (N.augmented_optimum_value h)
  have lower (i) (hi : 0 < g i) : 0 ≤ N.augmented.reduced (withSource π) i := by
    rcases i with a | v
    · have ha : 0 < N.cap a := by
        by_contra hn
        have hc : 0 < N.augmented.cap (.inl a) := hi.trans_le (hg.1.1 _)
        simp [augmented, unitCap, Nat.eq_zero_of_not_pos hn] at hc
      have hb : π (N.head a) ≤ π (N.tail a) + N.cost a := hπ a ha
      change 0 ≤ N.cost a + π (N.tail a) - π (N.head a)
      omega
    · have hb : π v ≤ 0 := hneg v
      change (0 : ℤ) ≤ 0 + 0 - π v
      omega
  have nonneg (i) (_ : i ∈ Finset.univ) : 0 ≤ N.augmented.reduced (withSource π) i * g i := by
    rcases Nat.eq_zero_or_pos (g i) with heq | hp
    · simp [heq]
    · exact mul_nonneg (lower i hp) (Int.natCast_nonneg _)
  have hsum : (∑ i, N.augmented.reduced (withSource π) i * g i) ≤ 0 := by
    rw [weighted_balance]
    have eq : (∑ v, withSource π v * MaxFlow.balance N.augmented.tail N.augmented.head g v) =
        -(∑ v, π v) := by
      simp [hg.1.2, Fintype.sum_option, withSource, supply]
    rw [eq, ← sub_eq_add_neg, sub_nonpos]
    exact (hg.2 f hf).trans_eq he
  intro i hi
  have hle := (Finset.single_le_sum nonneg (Finset.mem_univ i)).trans hsum
  have hz := (mul_eq_zero.mp (le_antisymm hle (nonneg i (Finset.mem_univ i)))).resolve_right
    (Int.ofNat_ne_zero.mpr hi.ne')
  exact (sub_eq_zero.mp hz).symm.trans (add_comm _ _)

include h in
/-- Normalize at any desired original vertex. -/
theorem normalized (hg : N.augmented.Best (supply V) g) {π : V → ℤ} (hp : N.Reads g π)
    (o : V) : N.Potential (fun v => π v - π o) ∧ π o - π o = 0 := by
  rw [N.reads_unique hg.1 hp (N.reads_sourcePrices h hg)]
  refine ⟨fun i hi => ?_, sub_self _⟩
  have := N.sourcePrices_spec h i hi
  dsimp only
  omega

end GraphicMI.CostNetwork
