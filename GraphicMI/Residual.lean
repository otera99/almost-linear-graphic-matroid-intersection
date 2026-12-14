module

public import GraphicMI.Potential
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int

/-!
# Integral dual potentials of minimizing circulations

The forward and reverse residual arcs are both kept. Zero capacity
effectively deletes an arc, even if both orientations have zero capacity.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

variable {V A : Type*} (N : CostNetwork V A) (g : A → ℕ)

def residual : CostNetwork V (A ⊕ A) where
  tail := Sum.elim N.tail N.head
  head := Sum.elim N.head N.tail
  cost := Sum.elim N.cost (fun a => -N.cost a)
  cap := Sum.elim (fun a => N.cap a - g a) g

def reduced (π : V → ℤ) (a : A) : ℤ := N.cost a + π (N.tail a) - π (N.head a)

theorem potential_iff (π : V → ℤ) :
    (N.residual g).Potential π ↔
      (∀ a, g a < N.cap a → 0 ≤ N.reduced π a) ∧
      (∀ a, 0 < g a → N.reduced π a ≤ 0) := by
  simp only [Potential, residual, Sum.forall, Sum.elim_inl, Sum.elim_inr, reduced]
  constructor
  · rintro ⟨hf, hb⟩
    exact ⟨fun a ha => by have := hf a (by omega); omega,
      fun a ha => by have := hb a ha; omega⟩
  · rintro ⟨hf, hb⟩
    exact ⟨fun a ha => by have := hf a (by omega); omega,
      fun a ha => by have := hb a ha; omega⟩

/-- Equation (27), valid for zero capacities as well. -/
theorem reduced_min {π : V → ℤ} (hπ : (N.residual g).Potential π) (a : A) (t : ℕ)
    (ht : t ≤ N.cap a) : N.reduced π a * g a ≤ N.reduced π a * t := by
  rcases lt_or_ge (g a) t with h | h
  · exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h.le)
      (((N.potential_iff g π).mp hπ).1 a (h.trans_le ht))
  rcases h.eq_or_lt with he | h'
  · rw [he]
  · exact mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr h)
      (((N.potential_iff g π).mp hπ).2 a ((Nat.zero_le t).trans_lt h'))

variable [Fintype A] [DecidableEq V]

theorem residual_nonneg (h : N.Minimizes g) (f : A ⊕ A → ℕ)
    (hf : (N.residual g).Circulation f) : 0 ≤ (N.residual g).value f := by
  let G (a : A) := g a + f (.inl a) - f (.inr a)
  have eq (a : A) : (G a : ℤ) = (g a : ℤ) + f (.inl a) - f (.inr a) := by
    have : f (.inr a) ≤ g a := hf.1 (.inr a)
    unfold G
    omega
  have hg : N.Circulation G := by
    constructor
    · intro a
      have : f (.inl a) ≤ N.cap a - g a := hf.1 (.inl a)
      have := h.1.1 a
      unfold G
      omega
    · intro v
      have he : MaxFlow.balance N.tail N.head G v =
          MaxFlow.balance N.tail N.head g v +
            MaxFlow.balance (N.residual g).tail (N.residual g).head f v := by
        unfold MaxFlow.balance
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [residual, Sum.elim_inl, Sum.elim_inr, eq]
        by_cases ht : N.tail a = v <;> by_cases hh : N.head a = v <;> simp [ht, hh] <;> omega
      rw [he, h.1.2, hf.2, add_zero]
  have he : N.value G = N.value g + (N.residual g).value f := by
    unfold value
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [residual, Sum.elim_inl, Sum.elim_inr, eq, mul_sub, mul_add, neg_mul]
    omega
  have := h.2 _ hg
  omega

theorem residual_potential [Fintype V] (h : N.Minimizes g) :
    ∃ π, (N.residual g).Potential π :=
  (N.residual g).exists_potential (N.residual_nonneg g h)

end GraphicMI.CostNetwork
