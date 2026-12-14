module

public import GraphicMI.Ram.PriceOrder
public import GraphicMI.Ram.NetworkOrder
public import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Supply the extra ordered solver call for Lemma 31. -/

@[expose] public section

namespace GraphicMI.Ram
open WordRAM MinCostFlow FlowDriver IndexOrder Filter Topology

variable {V A : Type*} (o : CodeOrder V A)

def CodeOrder.price : CodeOrder (Option V) ((A ⊕ A) ⊕ V) where
  n := o.n+1
  m := o.m+o.m+o.n
  nodes := (Equiv.optionEquivSumPUnit V).trans (cat o.nodes single)
  arcs := cat (cat o.arcs o.arcs) o.nodes

@[simp] theorem CodeOrder.price_some (v : V) :
    (o.price.nodes (some v)).val = (o.nodes v).val := rfl

@[simp] theorem CodeOrder.price_none : (o.price.nodes none).val = o.n := by
  change o.n + (single ()).val = o.n
  simp

namespace PriceOrder

variable [Fintype V] (P L : CostNetwork V A) (g : A → ℕ)
  {N d b m : ℕ}

theorem local_size :
    localSize (instanceOf o.price (P.residual g)) ≤ 3 * localSize (o.instanceOf L) := by
  simp only [localSize,nodes,arcs_count,CodeOrder.price,CodeOrder.instanceOf,
    CostNetwork.toInstance_m]
  change o.n+1+(o.m+o.m+o.n)+2 ≤ 3*(o.n+o.m+2)
  omega

theorem fits (hf : Conforms N b d m (o.instanceOf L))
    (hc : ∀ a, (P.cost a).natAbs ≤ N^d)
    (hV : o.n ≤ (N+2)^(b+d+8+1+2)) (hN : 2 ≤ N) :
    Fits N (3*(15*48)) (b+d+8+1+3) (instanceOf o.price (P.residual g)) := by
  have hn : (o.n : ℝ) ≤ ((N : ℝ)+2)*(15*48*Real.log (N+2)) := hf.1.1
  have ha : (o.m : ℝ)+2 ≤ ((N : ℝ)+2)*(15*48*Real.log (N+2)) := by
    simpa only [CodeOrder.instanceOf,CostNetwork.toInstance_m] using hf.1.2.1
  have pad (j : ℕ) (hj : j ≤ (N+2)^(b+d+8+1+2)) :
      (j : ℝ)+2 ≤ ((N : ℝ)+2)^(b+d+8+1+3) := by
    have hj' : (j : ℝ) ≤ ((N : ℝ)+2)^(b+d+8+1+2) := by exact_mod_cast hj
    have h₂ : 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have h₁ : 1 ≤ ((N : ℝ)+2)^(b+d+8+1+2) := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith
  have hcard : Fintype.card V = o.n := by simpa using Fintype.card_congr o.nodes
  refine ⟨?_,?_,?_,?_⟩
  · simp only [nodes,CodeOrder.price,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) o.m,Nat.cast_nonneg (α := ℝ) o.n]
  · simp only [arcs_count,CodeOrder.price,Nat.cast_add]
    linarith
  · exact (add_le_add_left (Nat.cast_le.mpr (capacity o.price (P.residual g))) 2).trans
      (pad _ (hcard.le.trans hV))
  · have hu : ∀ i, ((P.residual g).cost i).natAbs ≤ N^d := by
      rintro (a|a)
      · exact hc a
      · simpa [CostNetwork.residual] using hc a
    exact (add_le_add_left (Nat.cast_le.mpr (cost o.price (P.residual g) hu)) 2).trans
      (pad _ ((Nat.pow_le_pow_left (Nat.le_add_right N 2) d).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))

def Allowance (Q : Program) (c D N b d j : ℕ) (δ : ℝ) :=
  2 ≤ N ∧ widthBound (max D d) * bits N ≤ bits N / 4000 * bits N ∧
  ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] (o : CodeOrder V A)
    (P L : CostNetwork V A) (g : A → ℕ) (m : ℕ) (hg : P.Minimizes g),
    Conforms N b d m (o.instanceOf L) →
    (∀ i, (P.cost i).natAbs ≤ N^d) →
    ∃ t, Receipt o.price (P.residual g) Q c D N
      ((P.residual g).sourcePrices (P.residual_nonneg g hg)) t ∧
      Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ

def Solver : Prop :=
  ∃ Q : Program, Q.IsDeterministic ∧ ∃ c : ℕ, ∀ b d : ℕ, ∃ D : ℕ,
    ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Allowance Q c D N b d j δ

theorem solver_of_flow (h : MinCostFlowStatement) : Solver := by
  obtain ⟨Q,c,K,ε,hd,he,hs⟩ := h
  refine ⟨Q,hd,c,fun b d => ?_⟩
  obtain ⟨D,hD⟩ := hosted_eventually Q c K ε he [] (3*(15*48)) (b+d+8+1+3)
  refine ⟨D,fun j δ hδ => ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hD (j+2) δ hδ,parameters_of_fits (15*48) (b+d+8+1),
    host_limit (widthBound (max D d)),eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1800)]
    with N hrun hpar hlim hN hL
  refine ⟨hN,hlim,?_⟩
  intro V A _ _ _ o P L g m hg hf hc
  let S := P.residual g
  let I := instanceOf o.price S
  have hi := fits o P L g hf hc (hpar _ hf.1).1 hN
  have hv := valid o.price S
  have hnn := P.residual_nonneg g hg
  obtain ⟨out,t,hr,hanswer,htime⟩ := hs I hv (fun _ => false)
  obtain ⟨_,_,_,g',hg',_⟩ := S.augmented_optimum_value hnn
  obtain ⟨f,hbest,rfl⟩ := S.augmented.best_of_answer (CostNetwork.supply V)
    o.price.nodes o.price.arcs ⟨g',hg'⟩ hanswer
  obtain ⟨t',hh,hcost⟩ := hrun I hv hi _ ⟨t,htime,runsTo_of_deterministic hd hr⟩
  refine ⟨t',⟨f,hbest,S.reads_sourcePrices hnn hbest,hh⟩,?_⟩
  let z := Real.log ((N : ℝ)+2)
  change 1800 ≤ z at hL
  have hloc : (localSize I : ℝ) ≤ (m+1 : ℝ)*(z*z) := by
    have hl : (localSize I : ℝ) ≤ 3 * (localSize (o.instanceOf L) : ℝ) := by
      exact_mod_cast local_size o P L g
    have hm : (localSize (o.instanceOf L) : ℝ) ≤ (m+1 : ℝ)*(600*z) := hf.2
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1800*z ≤ z*z by nlinarith) (show 0 ≤ (m+1 : ℝ) by positivity)]
  have hz : 0 < z := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
  have hx := hcost.trans (mul_le_mul_of_nonneg_right hloc (Real.rpow_nonneg (by positivity) _))
  rw [pow_add] at hx
  unfold z at *
  linarith

end PriceOrder
end GraphicMI.Ram
