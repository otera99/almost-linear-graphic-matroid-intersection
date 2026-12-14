module

public import GraphicMI.CentroidDriver
public import GraphicMI.ScaledSize
public import GraphicMI.NetworkSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Solver promises for all dense encodings of the flexible layouts

Keep the additive one for empty split inputs. The global label bound
controls word sizes. The local label count controls the running time.
-/

@[expose] public section

namespace GraphicMI.Ram

open LGraph MinCostFlow

set_option synthInstance.maxSize 8192

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {X Y : Finset E} {N b A d k l : ℕ}

def Conforms (N b d m : ℕ) (I : Instance) :=
  Fits N (15 * 48) (b+d+8+1) I ∧
    (localSize I : ℝ) ≤ (m + 1 : ℝ) * (600 * Real.log ((N : ℝ)+2))

private theorem level_le (N : ℕ) :
    1 + Nat.clog 2 (2*N) ≤ 12 * (Nat.log 2 N + 1) :=
  (show 1 + Nat.clog 2 (2*N) ≤ classBudget N by
    have := classBudget_lower N
    omega).trans (classBudget_upper N)

private theorem gate_size (L : Scene G X N) (hn : 2 ≤ N) (hN : Fintype.card E ≤ N) :
    (Fintype.card L.shape.Gate : ℝ) ≤ ((N : ℝ)+2) * (48 * Real.log (N+2)) := by
  have hg := L.shape.gate_bound.trans (Nat.mul_le_mul (level_le N) (X.card_le_univ.trans hN))
  have h := (Nat.cast_le (α := ℝ)).mpr hg
  push_cast at h
  refine h.trans ?_
  rw [mul_comm _ (N : ℝ)]
  have hl := log_control hn
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

private theorem gate_local (L : Scene G X N) :
    Fintype.card L.shape.Gate ≤ (1 + Nat.clog 2 (2*N)) * Fintype.card E :=
  L.shape.gate_bound.trans (Nat.mul_le_mul_left _ X.card_le_univ)

private theorem local_bound {q m : ℕ} (hn : 2 ≤ N)
    (h : q ≤ 7 + 14 * m + 10 * ((1 + Nat.clog 2 (2*N)) * m)) :
    (q : ℝ) ≤ (m + 1 : ℝ) * (600 * Real.log ((N : ℝ)+2)) := by
  let B := 1 + Nat.clog 2 (2*N)
  have hc := (Nat.cast_le (α := ℝ)).mpr (level_le N)
  push_cast at hc
  have hlog := log_control hn
  have hcoef : 14 + 10 * (B : ℝ) ≤ 600 * Real.log ((N : ℝ)+2) := by
    unfold B
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  change q ≤ 7 + 14 * m + 10 * (B * m) at h
  apply ((Nat.cast_le (α := ℝ)).mpr h).trans
  push_cast
  have h7 : 7 ≤ 600 * Real.log ((N : ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  linarith [mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (α := ℝ) m)]

private theorem pad {I : Instance} (hf : Fits N (13 * 48) d I) :
    Fits N (15 * 48) d I := by
  have hlog : 0 ≤ Real.log ((N : ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h : ((N : ℝ)+2)*(13*48*Real.log (N+2)) ≤ ((N : ℝ)+2)*(15*48*Real.log (N+2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨hf.1.trans h,hf.2.1.trans h,hf.2.2⟩

variable (L : Scene G X N) (R : Scene H Y N)

theorem pair_conforms (o : PairOrder L R) (hn : 2 ≤ N) (hN : Fintype.card E ≤ N)
    (hk : k ≤ N) (hl : l ≤ N) (hA : A ≤ N ^ d)
    (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A) (ξ : E → Fin (perturbRange N b)) :
    Conforms N b d (Fintype.card E) (o.instanceOf (Coupling.network
      (L.shape.gates.network k N) (R.shape.gates.network l N) N (perturb a N ξ))) := by
  constructor
  · apply pad
    apply Gates.coupling_fits L.shape.gates R.shape.gates o.nodes o.arcs
      (C := N ^ (b+d+8)) (by omega) hk hl (perturb_magnitude hn hA a ha ξ)
    · have h : N ≤ N ^ (b+d+8) := Nat.le_pow (by omega)
      exact (add_le_add_left (Nat.cast_le.mpr h) 2).trans (magnitude_pad hn _)
    · exact magnitude_pad hn _
    · linarith [log_control hn,Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    · exact hN
    · simpa using X.card_le_univ.trans hN
    · simpa using Y.card_le_univ.trans hN
    · exact gate_size L hn hN
    · exact gate_size R hn hN
  · apply local_bound hn
    rw [localSize, CodeOrder.instanceOf, CostNetwork.toInstance_m]
    have h₁ := Fintype.card_congr o.nodes
    have h₂ := Fintype.card_congr o.arcs
    change o.n + o.m + 2 ≤ _
    simp only [Scene.Arc, Gates.Node,Coupling.Arc,Gates.Arc,Gates.Connector,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
      Fintype.card_bool,Fintype.card_coe] at h₁ h₂
    have := X.card_le_univ
    have := Y.card_le_univ
    have := gate_local L
    have := gate_local R
    omega

theorem split_conforms (o : SplitOrder L R) (hn : 2 ≤ N) (hN : Fintype.card E ≤ N)
    (hk : k ≤ N) (hl : l ≤ N) (hA : A ≤ N ^ d)
    (a : E ⊕ E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A) (ξ : E ⊕ E → Fin (perturbRange N b)) :
    Conforms N b d (Fintype.card E) (o.instanceOf (ScaledSplit.network
      (L.shape.gates.network k N) (R.shape.gates.network l N) N (perturb a N ξ))) := by
  constructor
  · apply Gates.split_fits L.shape.gates R.shape.gates o.nodes o.arcs
      (C := N ^ (b+d+8)) (by omega) hk hl (perturb_magnitude hn hA a ha ξ)
    · have h : N ≤ N ^ (b+d+8) := Nat.le_pow (by omega)
      exact (add_le_add_left (Nat.cast_le.mpr h) 2).trans (magnitude_pad hn _)
    · exact magnitude_pad hn _
    · linarith [log_control hn,Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    · exact hN
    · simpa using X.card_le_univ.trans hN
    · simpa using Y.card_le_univ.trans hN
    · exact gate_size L hn hN
    · exact gate_size R hn hN
  · apply local_bound hn
    rw [localSize, CodeOrder.instanceOf, CostNetwork.toInstance_m]
    have h₁ := Fintype.card_congr o.nodes
    have h₂ := Fintype.card_congr o.arcs
    change o.n + o.m + 2 ≤ _
    simp only [Scene.Arc, Gates.Node,ScaledSplit.Arc,Coupling.Arc,Gates.Arc,Gates.Connector,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
      Fintype.card_bool,Fintype.card_coe] at h₁ h₂
    have := X.card_le_univ
    have := Y.card_le_univ
    have := gate_local L
    have := gate_local R
    omega

end GraphicMI.Ram
