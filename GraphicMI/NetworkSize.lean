module

public import GraphicMI.Intersection
public import GraphicMI.CouplingSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Validate the solver's quantitative input promises for every possible
state of Algorithm 1 and every possible draw of the perturbation. -/

@[expose] public section
namespace GraphicMI

variable {E : Type*} {N b A d : ℕ}

theorem log_control (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) + 1 ≤ 4 * Real.log ((N : ℝ) + 2) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) (hpow.trans
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Real.log_pow] at hl
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  norm_num at h₂
  have hm := Real.log_le_log (by norm_num : 0 < (2 : ℝ))
    (show 2 ≤ (N : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) N])
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]

theorem perturb_magnitude (hN : 2 ≤ N) (ha : A ≤ N ^ d)
    (a : E → ℤ) (hab : ∀ e, (a e).natAbs ≤ A)
    (ξ : E → Fin (perturbRange N b)) (e : E) :
    (perturb a N ξ e).natAbs ≤ N ^ (b + d + 8) := by
  let R := perturbRange N b
  have hr : R ≤ N ^ (b + 3) := by
    rw [show b + 3 = 2 + (b + 1) by omega, pow_add]
    exact (perturbRange_upper (by omega : 0 < N) b).le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 2))
  have h := profit_power hN le_rfl hr ha
  let C := (N * R + 1) * A + R
  have hc : C ≤ profitBudget N R A :=
    (Nat.le_mul_of_pos_left C (by omega : 0 < N)).trans (Nat.le_succ _)
  refine le_trans ?_ (hc.trans h)
  unfold perturb
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul]
  have hξ : ((ξ e).val + 1 : ℤ).natAbs ≤ R := by
    have := (ξ e).isLt
    unfold R
    omega
  apply Nat.add_le_add _ hξ
  have hconst : ((N * R : ℕ) + 1 : ℤ).natAbs = N * R + 1 := by omega
  rw [hconst]
  exact Nat.mul_le_mul_left _ (hab e)

theorem magnitude_pad (hN : 2 ≤ N) (j : ℕ) :
    (↑(N ^ j) : ℝ) + 2 ≤ (N + 2 : ℝ) ^ (j + 1) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Nat.cast_pow, pow_succ']
  have hp : 1 ≤ (N : ℝ) ^ j := one_le_pow₀ (by linarith)
  have he : (N : ℝ) ^ j ≤ ((N : ℝ) + 2) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith

namespace LGraph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [Fintype E] [DecidableEq E] {G : LGraph V E} {H : LGraph W E} {X Y : Finset E}

theorem TreeCuts.gate_size (P : G.TreeCuts X) (hN : 2 ≤ N) (hn : Fintype.card E ≤ N) :
    (Fintype.card (P.Site N) : ℝ) ≤ ((N : ℝ) + 2) * (48 * Real.log (N + 2)) := by
  have hh : (1 + Nat.clog 2 (2 * N)) ≤ 12 * (Nat.log 2 N + 1) :=
    (show 1 + Nat.clog 2 (2 * N) ≤ classBudget N by
      have := classBudget_lower N
      omega).trans (classBudget_upper N)
  have hg := (P.gate_bound N).trans (Nat.mul_le_mul hh ((Finset.card_le_univ X).trans hn))
  have h := (Nat.cast_le (α := ℝ)).mpr hg
  push_cast at h
  refine h.trans ?_
  rw [mul_comm _ (N : ℝ)]
  have hl := log_control hN
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem network_fits (hN : 2 ≤ N) (hn : Fintype.card E ≤ N)
    (hl : G.Loopless) (hr : H.Loopless) (hx : G.SpanningForest X) (hy : H.SpanningForest Y)
    (ha : A ≤ N ^ d) (a : E → ℤ) (hab : ∀ e, (a e).natAbs ≤ A)
    (ξ : E → Fin (perturbRange N b)) :
    Fits N (13 * 48) (b + d + 8 + 1)
      ((Coupling.network (G.side hl hn X hx).net (H.side hr hn Y hy).net N
        (perturb a N ξ)).toInstance (Fintype.equivFin _) (Fintype.equivFin _)) := by
  let L := (G.treeCuts hx).placement hl ((Finset.card_le_univ X).trans hn)
  let R := (H.treeCuts hy).placement hr ((Finset.card_le_univ Y).trans hn)
  apply Gates.coupling_fits L.gates R.gates _ _ (C := N ^ (b + d + 8))
    (by omega) (by omega) (by omega) (perturb_magnitude hN ha a hab ξ)
  · have h : N ≤ N ^ (b + d + 8) := Nat.le_pow (by omega)
    exact (add_le_add_left (Nat.cast_le.mpr h) 2).trans (magnitude_pad hN _)
  · exact magnitude_pad hN _
  · linarith [log_control hN, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  · exact hn
  · simpa using (Finset.card_le_univ X).trans hn
  · simpa using (Finset.card_le_univ Y).trans hn
  · exact (G.treeCuts hx).gate_size hN hn
  · exact (H.treeCuts hy).gate_size hN hn

end LGraph
end GraphicMI
