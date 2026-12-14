module

public import GraphicMI.CentroidBounds
public import GraphicMI.ScaledBatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-record solver charges on adaptive sequences

We give every call the same global input parameter for its word size.
The sum is linear in the local label count up to an arbitrarily small
power of the global input size. The logarithmic multiplier permits
additional overhead when many subproblems are solved sequentially.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM MinCostFlow Filter Topology

universe u v

variable {p : Program} {c H N R m A b d j : ℕ} {δ : ℝ}

def Budget (p : Program) (c H N b d j : ℕ) (δ : ℝ) : Prop :=
  2 ≤ N ∧ ∀ A ≤ N ^ d, ∀ R ≤ max (trialRounds N b A) (scaledRounds N b A),
    ∀ {V : Type u} {U : Type v} [Fintype U] [DecidableEq V]
      (o : CodeOrder V U) (L : CostNetwork V U) (m : ℕ),
      Conforms N b d m (o.instanceOf L) →
      o.Executed L p c N H ∧
        (R : ℝ) * (Real.log ((N : ℝ)+2)^j * (o.dispatch L p c N).time) ≤
          (m+1 : ℝ) * ((N : ℝ)+2)^δ

private theorem normalize_budget {L X : ℝ} {t : ℕ} (hL : 600 ≤ L)
    (hR : (R : ℝ) ≤ L^4) (hX : 0 ≤ X)
    (h : L^(j+6) * (t : ℝ) ≤ (m+1 : ℝ) * (600*L) * X) :
    (R : ℝ) * (L^j * (t : ℝ)) ≤ (m+1 : ℝ) * X := by
  have hpos : 0 < L := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
  calc
    _ ≤ L^4 * (L^j * (t : ℝ)) * L^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity)) (sq_nonneg _)
    _ = L^(j+6) * (t : ℝ) := by ring
    _ ≤ (m+1 : ℝ) * (600*L) * X := h
    _ ≤ (m+1 : ℝ) * (L*L) * X := by gcongr
    _ = (m+1 : ℝ) * X * L^2 := by ring

theorem TableSolver.budget (h : TableSolver.{u,v}) :
    ∃ p : Program, p.IsDeterministic ∧ ∀ b d : ℕ, ∃ c H : ℕ,
      ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Budget.{u,v} p c H N b d j δ := by
  obtain ⟨p,hp,h⟩ := h.uniform
  refine ⟨p,hp,fun b d => ?_⟩
  obtain ⟨c,H,h⟩ := h (15*48) (b+d+8+1)
  refine ⟨c,H,fun j δ hδ => ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h (j+6) δ hδ,eventually_ge_atTop 2,trialRounds_eventually b d,
    scaledRounds_eventually b d,(Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop 600)] with N hN hn h₁ h₂ hL
  let L := Real.log ((N : ℝ)+2)
  change 600 ≤ L at hL
  refine ⟨hn,?_⟩
  intro A ha R hr V U _ _ o M m hi
  have hs := hN o M hi.1
  have hR : (R : ℝ) ≤ L^4 := by
    have h₁' : (trialRounds N b A : ℝ) ≤ L^4 :=
      (h₁ A ha).trans (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide))
    exact ((Nat.cast_le (α := ℝ)).mpr hr).trans (by rw [Nat.cast_max]; exact max_le h₁' (h₂ A ha))
  exact ⟨hs.1,normalize_budget hL hR (Real.rpow_nonneg (by positivity) _)
    (hs.2.trans (mul_le_mul_of_nonneg_right hi.2 (Real.rpow_nonneg (by positivity) _)))⟩

/-- A charge for the same output used in the transition. -/
def CodeOrder.Delivered {V : Type u} {U : Type v} [Fintype U] [DecidableEq V]
    (o : CodeOrder V U) (L : CostNetwork V U) (p : Program) (c H N : ℕ) (t : ℕ) :=
  o.words L c N ≤ H * bits N ∧ o.Runs L p c N (o.dispatch L p c N).flow t

def Transcript (N m R j : ℕ) (δ : ℝ) (claim : Fin R → ℕ → Prop) :=
  ∃ t : Fin R → ℕ, (∀ i, claim i (t i)) ∧
    Real.log ((N : ℝ)+2)^j * (∑ i, (t i : ℝ)) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ

theorem transcript {claim : Fin R → ℕ → Prop}
    (h : ∀ i, ∃ t, claim i t ∧
      (R : ℝ) * (Real.log ((N : ℝ)+2)^j * (t : ℝ)) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ) :
    Transcript N m R j δ claim := by
  choose t ht hs using h
  refine ⟨t,ht,?_⟩
  by_cases hr : R = 0
  · subst R
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)).trans_eq ?_
  simp [nsmul_eq_mul]

end GraphicMI.Ram
