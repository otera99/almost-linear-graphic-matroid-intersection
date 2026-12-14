module

public import GraphicMI.SupplySolver
public import GraphicMI.RoundSolver
import Mathlib.Tactic.Linarith

/-!
# One additional encoded solver call for Lemma 31

This bound charges the min-cost flow program on the augmented input.
It does not charge for constructing the input or reading the prices by
a graph traversal on the support of the returned flow.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

open MinCostFlow WordRAM Filter Topology

universe u v

variable {V : Type u} {A : Type v} [Fintype V] [Fintype A] (N : CostNetwork V A)

noncomputable def priceInput : Instance :=
  N.augmented.instanceD (supply V) (Fintype.equivFin _) (Fintype.equivFin _)

noncomputable def priceOutput (g : A ⊕ V → ℕ) : List ℕ :=
  N.augmented.outputD (supply V) (Fintype.equivFin _) (Fintype.equivFin _) g

theorem priceInput_valid : N.priceInput.IsValid :=
  N.augmented.instanceD_valid _ _ _

theorem priceInput_capacity : N.priceInput.maxCapacity ≤ Fintype.card V := by
  apply instanceD_capacity
  · rintro (a | x)
    · change Fintype.card V * min (N.cap a) 1 ≤ Fintype.card V
      exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans_eq (Nat.mul_one _)
    · exact le_rfl
  · rintro (_ | x)
    · simp [supply]
    · exact Fintype.card_pos_iff.mpr ⟨x⟩

theorem priceInput_cost {C : ℕ} (hc : ∀ a, (N.cost a).natAbs ≤ C) :
    N.priceInput.maxCost ≤ C := by
  apply N.augmented.toInstance_maxCost (Fintype.equivFin _) (Fintype.equivFin _)
  rintro (a | x)
  · exact hc a
  · exact Nat.zero_le _

/-- Numbering and changing capacities or costs do not alter the numbers
of arcs and vertices. Taking all residual arcs and adding a source
increases the size bound by a factor of at most three. -/
theorem residual_price_fits (g : A → ℕ) (P : CostNetwork V A)
    {m d k C : ℕ} {B : ℝ}
    (hf : Fits m B d (P.toInstance (Fintype.equivFin _) (Fintype.equivFin _)))
    (hc : ∀ a, (N.cost a).natAbs ≤ C)
    (hV : (Fintype.card V : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ k)
    (hC : (C : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ k) :
    Fits m (3 * B) k (N.residual g).priceInput := by
  have hn : (Fintype.card V : ℝ) ≤ ((m : ℝ) + 2) * (B * Real.log ((m : ℝ) + 2)) := hf.1
  have ha : (Fintype.card A : ℝ) + 2 ≤ ((m : ℝ) + 2) * (B * Real.log ((m : ℝ) + 2)) := by
    simpa only [toInstance_m] using hf.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Fintype.card (Option V) : ℝ) ≤ _
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A),
      Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  · rw [priceInput, instanceD_m, Fintype.card_sum, Fintype.card_sum,
      Nat.cast_add, Nat.cast_add]
    linarith
  · exact (add_le_add_left (Nat.cast_le.mpr (N.residual g).priceInput_capacity) 2).trans hV
  · have hu : ∀ i, ((N.residual g).cost i).natAbs ≤ C := by
      rintro (a | a)
      · exact hc a
      · simpa [residual] using hc a
    exact (add_le_add_left (Nat.cast_le.mpr ((N.residual g).priceInput_cost hu)) 2).trans hC

variable [DecidableEq V]

def PriceCall (p : Program) (c m D : ℕ) (δ : ℝ) : Prop :=
  let I := N.priceInput
  wordSize c I.encode ≤ D * (Nat.log 2 (m + 2) + 1) ∧
    ∃ (f : A ⊕ V → ℕ) (t : ℕ), N.augmented.Best (supply V) f ∧
      (∃! π, N.Reads f π) ∧ (t : ℝ) ≤ ((m : ℝ) + 2) ^ (1 + δ) ∧
      ∀ ω, RunsTo (wordSize c I.encode) p I.encode ω (N.priceOutput f) t

theorem price_solver (hs : SparseFlowStatement) :
    ∃ (p : Program) (c : ℕ), p.IsDeterministic ∧
      ∀ B : ℝ, 1 ≤ B → ∀ d : ℕ, ∃ D : ℕ, ∀ δ : ℝ, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ {V : Type u} {A : Type v} [Fintype V] [Fintype A]
          [DecidableEq V] (N : CostNetwork V A),
          (∀ g, N.Circulation g → 0 ≤ N.value g) → Fits m B d N.priceInput →
          N.PriceCall p c m D δ := by
  obtain ⟨p, c, hd, _, solve⟩ := hs
  refine ⟨p, c, hd, ?_⟩
  intro B hB d
  obtain ⟨D, ht⟩ := solve B hB d
  refine ⟨D, fun δ hδ => ?_⟩
  filter_upwards [ht 0 δ hδ] with m hm
  intro V A _ _ _ N h hf
  obtain ⟨hw, hcall⟩ := hm N.priceInput N.priceInput_valid hf
  obtain ⟨out, t, hrun, hanswer, htime⟩ := hcall (fun _ => false)
  obtain ⟨_, _, _, g, hg, _⟩ := N.augmented_optimum_value h
  obtain ⟨f, hbest, rfl⟩ := N.augmented.best_of_answer (supply V)
    (Fintype.equivFin _) (Fintype.equivFin _) ⟨g, hg⟩ hanswer
  rw [pow_zero, one_mul] at htime
  have hr := N.reads_sourcePrices h hbest
  exact ⟨hw, f, t, hbest, ⟨_, hr, fun _ hp => N.reads_unique hbest.1 hp hr⟩,
    htime, runsTo_of_deterministic hd hrun⟩

/-- The unperturbed cost network and the one used in the last trial
have identical vertex and arc types. A bound for the latter therefore
supplies all size estimates needed by the last solver call. -/
theorem residual_solver (hs : SparseFlowStatement) :
    ∃ (p : Program) (c : ℕ), p.IsDeterministic ∧
      ∀ B : ℝ, 1 ≤ B → ∀ d : ℕ, ∃ D : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ {V : Type u} {A : Type v} [Fintype V] [Fintype A] [DecidableEq V]
        (N P : CostNetwork V A) (g : A → ℕ),
        N.Minimizes g → Fits m B d (P.toInstance (Fintype.equivFin _) (Fintype.equivFin _)) →
        (∀ a, (N.cost a).natAbs ≤ m ^ d) → (N.residual g).PriceCall p c m D δ := by
  obtain ⟨p, c, hd, solve⟩ := price_solver.{u,v} hs
  refine ⟨p, c, hd, ?_⟩
  intro B hB d
  obtain ⟨D, hD⟩ := solve (3 * B) (by linarith) (d + 3)
  refine ⟨D, fun δ hδ => ?_⟩
  filter_upwards [hD δ hδ, parameters_of_fits B d, eventually_ge_atTop 2] with m hm hpar hsize
  intro V A _ _ _ N P g hg hf hc
  have hV : Fintype.card V ≤ (m + 2) ^ (d + 2) := (hpar _ hf).1
  have pad (j : ℕ) (hj : j ≤ (m + 2) ^ (d + 2)) :
      (j : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ (d + 3) := by
    have h₁ : (j : ℝ) ≤ ((m : ℝ) + 2) ^ (d + 2) := by exact_mod_cast hj
    have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hsize
    have h₃ : 1 ≤ ((m : ℝ) + 2) ^ (d + 2) := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith
  refine hm _ (N.residual_nonneg g hg) (N.residual_price_fits g P hf hc (pad _ hV) (pad _ ?_))
  exact (Nat.pow_le_pow_left (Nat.le_add_right m 2) d).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d 2))

end GraphicMI.CostNetwork
