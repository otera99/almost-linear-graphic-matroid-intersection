module

public import GraphicMI.MaxFlow
import Mathlib.Algebra.Order.Ring.Int

/-!
# Eliminating cycles from a flow to a single destination

If an arc leaves the unique possible demand vertex, its head admits a
unit return flow to that vertex in the remaining capacities. Otherwise
a minimum cut would contradict the sign of the balances.
-/

@[expose] public section

namespace GraphicMI.MaxFlow

variable {V A : Type*} [DecidableEq V] [Fintype A] (tail head : A → V)

theorem balance_change [DecidableEq A] (f : A → ℕ) (a : A) (n : ℕ) (v : V) :
    balance tail head (Function.update f a n) v - balance tail head f v =
      (if tail a = v then (n : ℤ) - f a else 0) -
      (if head a = v then (n : ℤ) - f a else 0) := by
  unfold balance
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · rw [Function.update_self]
    split <;> split <;> omega
  · intro b _ hba
    rw [Function.update_of_ne hba, sub_self]
  · simp

theorem cycle_from_outflow [Fintype V] (cap : A → ℕ) (a : A)
    (hbal : ∀ v, tail a ≠ v → 0 ≤ balance tail head cap v)
    (ha : 0 < cap a) :
    ∃ g : A → ℕ, (∀ i, g i ≤ cap i) ∧ (∀ v, balance tail head g v = 0) ∧ 0 < g a := by
  classical
  let rem := Function.update cap a (cap a - 1)
  rcases augment_to_or_cut tail head rem (fun _ => 0) (head a) (fun v => tail a = v)
      (fun _ => Nat.zero_le _) with ⟨x, rfl, f, hcap, hf⟩ | ⟨S, hs, hout, hcut⟩
  · refine ⟨Function.update f a (f a + 1), ?_, ?_, by simp⟩
    · intro i
      have hi := hcap i
      by_cases h : i = a
      · subst i
        simp [rem] at hi
        rw [Function.update_self]
        omega
      · simpa [rem, Function.update_of_ne h] using hi
    · intro v
      have hv := hf v
      have h0 : balance tail head (fun _ => 0) v = 0 := by simp [balance]
      rw [h0] at hv
      have := balance_change tail head f a (f a + 1) v
      split_ifs at hv this <;> omega
  · exfalso
    have hzero : (∑ v ∈ S, balance tail head (fun _ => 0) v) = 0 := by simp [balance]
    have hle := balance_le_cut tail head rem rem (fun _ => le_rfl) S
    have hp : 0 < ∑ v ∈ S, balance tail head rem v := by
      apply Finset.sum_pos'
      · intro v hv
        have ht := hout v hv
        have := balance_change tail head cap a (cap a - 1) v
        have h := hbal v ht
        unfold rem
        rw [ite_eq_right ht] at this
        split at this <;> omega
      · refine ⟨head a, hs, ?_⟩
        have ht := hout _ hs
        have := balance_change tail head cap a (cap a - 1) (head a)
        have h := hbal _ ht
        unfold rem
        rw [ite_eq_right ht, ite_eq_left rfl] at this
        omega
    omega

end GraphicMI.MaxFlow
