module

public import GraphicMI.Ram.ReductionReceipt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform time bound for dispatch, allowing for the cost of
constructing the instance and calling the linked subroutine. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM MinCostFlow Filter Topology FlowDriver

theorem size_le_time {Q : Program} {c D N t : ℕ} {I : Instance} {out : List ℕ}
    (h : Hosted Q c D N [] I out t) : localSize I ≤ t := by
  obtain ⟨_,_,_,ht⟩ := h.2.2.1
  exact (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < bits N from Nat.succ_pos _) 2)).trans
    ((Nat.le_add_left (reserve I N) _).trans ht)

variable {m R j : ℕ}

private theorem normalize {L X : ℝ} {t : ℕ} (hL : 1001 ≤ L)
    (hR : (R : ℝ) ≤ L^4) (hX : 0 ≤ X)
    (h : L^(j+7) * (t : ℝ) ≤ (m+1 : ℝ) * (600*L) * X) :
    (R : ℝ) * (L^j * ((1001*t : ℕ) : ℝ)) ≤ (m+1 : ℝ) * X := by
  have hpos : 0 < L := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < L^3 by positivity)
  push_cast
  calc
    _ ≤ L^4 * (L^j * (1001*(t : ℝ))) * L^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity)) (by positivity)
    _ = 1001 * (L^(j+7) * (t : ℝ)) := by ring
    _ ≤ 1001 * ((m+1 : ℝ) * (600*L) * X) := by gcongr
    _ = (m+1 : ℝ) * X * (1001 * 600 * L) := by ring
    _ ≤ (m+1 : ℝ) * X * (L * L * L) := by gcongr; linarith
    _ = (m+1 : ℝ) * X * L^3 := by ring

/-- A single allowance covers all orders, all states reached on all tapes
and all local input sizes (including zero). -/
def Allowance (Q : Program) (c D N b d j : ℕ) (δ : ℝ) :=
  2 ≤ N ∧ widthBound D * bits N ≤ bits N / 4000 * bits N ∧
  ∀ A ≤ N ^ d, ∀ R ≤ max (trialRounds N b A) (scaledRounds N b A),
    ∀ {V U : Type} [Fintype U] [DecidableEq V]
      (o : CodeOrder V U) (L : CostNetwork V U) (m : ℕ),
      Conforms N b d m (o.instanceOf L) →
      ∃ t, Receipt o L Q c D N t ∧
        (R : ℝ) * (Real.log ((N : ℝ)+2)^j * ((1001*t : ℕ) : ℝ)) ≤
          (m+1 : ℝ) * ((N : ℝ)+2)^δ

def Solver : Prop :=
  ∃ Q : Program, Q.IsDeterministic ∧ ∃ c : ℕ, ∀ b d : ℕ, ∃ D : ℕ,
    ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Allowance Q c D N b d j δ

theorem solver_of_circulation (h : CirculationStatement) : Solver := by
  obtain ⟨Q,c,K,ε,hd,he,hs⟩ := CostNetwork.solver_of_circulation.{0,0} h
  refine ⟨Q,hd,c,fun b d => ?_⟩
  obtain ⟨D,hD⟩ := hosted_eventually Q c K ε he [] (15*48) (b+d+8+1)
  refine ⟨D,fun j δ hδ => ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hD (j+7) δ hδ,host_limit (widthBound D),eventually_ge_atTop 2,
    trialRounds_eventually b d,scaledRounds_eventually b d,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1001)]
    with N hN hlim hn h₁ h₂ hL
  let L := Real.log ((N : ℝ)+2)
  change 1001 ≤ L at hL
  refine ⟨hn,hlim,?_⟩
  intro A ha R hr V U _ _ o P m hi
  obtain ⟨g,hg,hrun⟩ := (hs P o.nodes o.arcs).fixed hd
  obtain ⟨t,hh,htime⟩ := hN _ (P.toInstance_valid o.nodes o.arcs) hi.1 _ hrun
  have hR : (R : ℝ) ≤ L^4 := by
    have h₁' : (trialRounds N b A : ℝ) ≤ L^4 :=
      (h₁ A ha).trans (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide))
    exact ((Nat.cast_le (α := ℝ)).mpr hr).trans (by rw [Nat.cast_max]; exact max_le h₁' (h₂ A ha))
  exact ⟨t,receipt o P hg hh hlim hd,normalize hL hR (Real.rpow_nonneg (by positivity) _)
    (htime.trans (mul_le_mul_of_nonneg_right hi.2 (Real.rpow_nonneg (by positivity) _)))⟩

end GraphicMI.Ram.Reduction
