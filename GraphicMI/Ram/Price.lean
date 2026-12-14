module

public import GraphicMI.Ram.HostedTrial
public import GraphicMI.PotentialSolver
public import GraphicMI.Certified
import Mathlib.Tactic.Linarith

/-! Price extraction via a linked min-cost transshipment call on the
residual network. The time bound includes the caller's argument handling. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM Filter Topology MinCostFlow

universe u

structure PriceProgram where
  program : Program
  c : ℕ
  K : ℝ
  ε : ℕ → ℝ
  deterministic : program.IsDeterministic
  tends : Tendsto ε atTop (𝓝 0)
  solve : ∀ {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]
    (P : CostNetwork V A), (∀ g, P.Circulation g → 0 ≤ P.value g) →
    ∃ f, ∃ t : ℕ, P.augmented.Best (CostNetwork.supply V) f ∧
      (t : ℝ) ≤ timeBound K ε P.priceInput ∧
      ∀ ω, RunsTo (wordSize c P.priceInput.encode) program P.priceInput.encode ω
        (P.priceOutput f) t

theorem PriceProgram.of_flow (hs : MinCostFlowStatement) : Nonempty PriceProgram.{u} := by
  obtain ⟨p,c,K,ε,hd,ht,hsolve⟩ := hs
  refine ⟨⟨p,c,K,ε,hd,ht,?_⟩⟩
  intro V A _ _ _ P h
  obtain ⟨out,t,hrun,hanswer,htime⟩ := hsolve P.priceInput P.priceInput_valid (fun _ => false)
  obtain ⟨_, _, _, g, hg, _⟩ := P.augmented_optimum_value h
  obtain ⟨f, hbest, rfl⟩ := P.augmented.best_of_answer (CostNetwork.supply V)
    (Fintype.equivFin _) (Fintype.equivFin _) ⟨g, hg⟩ hanswer
  exact ⟨f,t,hbest,htime,runsTo_of_deterministic hd hrun⟩

variable {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]

def PriceProgram.Receipt (C : PriceProgram.{u}) (args : List Expr)
    (D N : ℕ) (P : CostNetwork V A) (π : V → ℤ) (t : ℕ) : Prop :=
  ∃ f, P.augmented.Best (CostNetwork.supply V) f ∧ P.Reads f π ∧
    Hosted C.program C.c D N args P.priceInput (P.priceOutput f) t

theorem PriceProgram.residual (C : PriceProgram.{u}) (args : List Expr) (B : ℝ) (d : ℕ) :
    ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]
        (P S : CostNetwork V A) (g : A → ℕ), P.Minimizes g →
        Fits N B d (S.toInstance (Fintype.equivFin _) (Fintype.equivFin _)) →
        (∀ i, (P.cost i).natAbs ≤ N ^ d) →
        ∃ π t, C.Receipt args D N (P.residual g) π t ∧
          (t : ℝ) ≤ ((N : ℝ) + 2) ^ (1+δ) := by
  obtain ⟨D,hD⟩ := hosted_eventually C.program C.c C.K C.ε C.tends args (3*B) (d+3)
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨D,fun δ hδ => ?_⟩
  filter_upwards [hD 5 δ hδ,parameters_of_fits B d,eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (max 1 (2*(3*B))))] with N h hpar hN hL
  intro V A _ _ _ P S g hg hf hc
  have hV : Fintype.card V ≤ (N+2)^(d+2) := (hpar _ hf).1
  have pad (j : ℕ) (hj : j ≤ (N+2)^(d+2)) :
      (j : ℝ) + 2 ≤ ((N : ℝ) + 2)^(d+3) := by
    have h₁ : (j : ℝ) ≤ ((N : ℝ) + 2)^(d+2) := by exact_mod_cast hj
    have h₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h₃ : 1 ≤ ((N : ℝ) + 2)^(d+2) := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith
  have hf' := P.residual_price_fits g S hf hc (pad _ hV) (pad _
    ((Nat.pow_le_pow_left (Nat.le_add_right N 2) d).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d 2))))
  have hnn := P.residual_nonneg g hg
  obtain ⟨f,t,hbest,ht,hrun⟩ := C.solve _ hnn
  obtain ⟨t',hhost,hc'⟩ := h _ (P.residual g).priceInput_valid hf' _
    ⟨t,ht,hrun⟩
  refine ⟨_,t',⟨f,hbest,(P.residual g).reads_sourcePrices hnn hbest,hhost⟩,?_⟩
  have hb : ((1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 2)^3 :=
    by rw [Nat.cast_one]; exact one_le_pow₀ (max_le_iff.mp hL).1
  simpa using absorb N 1 t' hf' hL hb hc'

end GraphicMI.Ram
