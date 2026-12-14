module

public import GraphicMI.ScaledImplementation
public import GraphicMI.Ram.FlowCall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separate SPLIT invocations charged by the number of local labels

This bound applies uniformly to every request, with the same global
size parameter N. It permits independent calls to the circulation solver
without modifying tie breaking. The additive one accounts for the fixed
network overhead even if a child receives no labels.
-/

@[expose] public section

namespace GraphicMI

open Filter Topology MinCostFlow WordRAM

universe u v w e x

namespace Gates

variable {E O D O' D' : Type*} [Fintype E]
  [Fintype O] [Fintype O'] [Fintype D] [Fintype D']

theorem split_local_size (L : Gates E O D) (R : Gates E O' D') (k l N : ℕ) (w : E ⊕ E → ℤ)
    (ho : Fintype.card O ≤ Fintype.card E) (ho' : Fintype.card O' ≤ Fintype.card E)
    {B : ℕ} (hd : Fintype.card D ≤ B * Fintype.card E)
    (hd' : Fintype.card D' ≤ B * Fintype.card E) :
    localSize ((ScaledSplit.network (L.network k N) (R.network l N) N w).toInstance
      (Fintype.equivFin _) (Fintype.equivFin _)) ≤
      7 + 14 * Fintype.card E + 10 * (B * Fintype.card E) := by
  rw [localSize, CostNetwork.toInstance_m]
  change Fintype.card ((E ⊕ Unit) ⊕ Node E O D ⊕ Node E O' D') +
    Fintype.card (ScaledSplit.Arc E (Arc E O D) (Arc E O' D')) + 2 ≤ _
  simp only [Node, ScaledSplit.Arc, Coupling.Arc, Arc, Connector, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_prod, Fintype.card_bool]
  omega

end Gates

namespace LGraph

variable {V : Type v} {E : Type e} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {k l N : ℕ} (G : LGraph V E) (hG : G.Loopless) (hN : Fintype.card (E ⊕ E) ≤ N)
  (hk : 0 < k) (hl : 0 < l)

set_option synthInstance.maxSize 8192 in
theorem splitSchedule_size (hn : 2 ≤ N) (w : E ⊕ E → ℤ) (s : ScaledState G G) :
    (localSize (((G.splitSchedule hG hN hk hl).build w s).input) : ℝ) ≤
      (Fintype.card E + 1 : ℝ) * (600 * Real.log ((N : ℝ) + 2)) := by
  have he : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans he)
  let R := (G.treeCuts s.2.property).placement hG (s.2.val.card_le_univ.trans he)
  let B := 1 + Nat.clog 2 (2 * N)
  have sites (T : Finset E) (ht : G.SpanningForest T) :
      Fintype.card ((G.treeCuts ht).Site N) ≤ B * Fintype.card E :=
    ((G.treeCuts ht).gate_bound N).trans (Nat.mul_le_mul_left _ T.card_le_univ)
  have hs := Gates.split_local_size L.gates R.gates k l N w
    (by simpa using s.1.val.card_le_univ) (by simpa using s.2.val.card_le_univ)
    (sites _ s.1.property) (sites _ s.2.property)
  have hb : B ≤ 12 * (Nat.log 2 N + 1) :=
    (show B ≤ classBudget N by
      have := classBudget_lower N
      unfold B
      omega).trans (classBudget_upper N)
  have hc := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at hc
  have hlog := log_control hn
  have hcoef : 14 + 10 * (B : ℝ) ≤ 600 * Real.log ((N : ℝ) + 2) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  apply ((Nat.cast_le (α := ℝ)).mpr hs).trans
  push_cast
  have h7 : 7 ≤ 600 * Real.log ((N : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  linarith [mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

end LGraph

namespace ScaledCall

variable {V : Type v} {W : Type w} {E : Type e} {X : Type x} [DecidableEq E]
  {k l N : ℕ} {G : LGraph V E} {H : LGraph W E} {P : ScaledModel E X k l}
  {a : X → ℤ} {s : ScaledState G H}

/-- The cost covers a real subroutine call. Also retain the unconditional
execution witness of the standalone solver on the same encoded input. -/
def Billed (C : ScaledCall.{u,v,w,e,x} P a N s) (F : ScaledSolver.{u})
    (args : List Expr) (D t : ℕ) : Prop :=
  (∃ t₀ ≤ t, C.Executes F D t₀) ∧
    Ram.Hosted F.program F.c D N args C.input
      (C.net.output (Fintype.equivFin _) (Fintype.equivFin _) (F.solve C.net).val) t

theorem billed (C : ScaledCall.{u,v,w,e,x} P a N s) (F : ScaledSolver.{u})
    (args : List Expr) {D t : ℕ} (hc : Ram.Available C.input N)
    (hi : Ram.Controlled C.input N D) (h : C.Executes F D t) :
    C.Billed F args D (Ram.chargeTime F.program F.c t C.input args N) := by
  refine ⟨⟨t,?_,h⟩,Ram.hosted_of_run args hc hi h.1 h.2⟩
  have hpos : 1 ≤ runnerScale F.program := by unfold runnerScale; omega
  have h₁ := Nat.le_mul_of_pos_left
    (t + C.input.encode.length + wordSize F.c C.input.encode + 1) hpos
  unfold Ram.chargeTime Ram.runnerCost
  omega

end ScaledCall

namespace ScaledSchedule

variable {V : Type v} {W : Type w} {E : Type e} {X : Type x} [DecidableEq E] [Fintype E]
  {k l N A b : ℕ} {G : LGraph V E} {H : LGraph W E} {P : ScaledModel E X k l}

def Receipts (Q : ScaledSchedule.{u,v,w,e,x} P G H N) (F : ScaledSolver.{u})
    (args : List Expr) (D : ℕ) (a : X → ℤ) (τ : ScaledInput X (scaledAlphabet k l N) N b A)
    (t : Fin (scaledRounds N b A) → ℕ) : Prop :=
  let w := perturb a N τ.1
  let L := Q.plan F w
  ∀ i, (Q.build w (L.state τ.2 i.val)).Billed F args D (t i)

end ScaledSchedule

namespace ScaledSolver

private theorem local_total {N r j : ℕ} {δ : ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hL : 1500 ≤ Real.log ((N : ℝ) + 2)) (hr : (r : ℝ) ≤ Real.log ((N : ℝ) + 2) ^ 4)
    (t : Fin r → ℕ) (h : ∀ i, Real.log ((N : ℝ) + 2) ^ (j + 6) * t i ≤
      c * (1500 * Real.log ((N : ℝ) + 2)) * ((N : ℝ) + 2) ^ δ) :
    Real.log ((N : ℝ) + 2) ^ j * (∑ i, (t i : ℝ)) ≤ c * ((N : ℝ) + 2) ^ δ := by
  let X := (N : ℝ) + 2
  let L := Real.log X
  change 1500 ≤ L at hL
  have hp : 0 < L := by linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hx : 0 ≤ X ^ δ := Real.rpow_nonneg (by unfold X; positivity) _
  apply le_of_mul_le_mul_left _ (pow_pos hp 6)
  calc
    _ = L ^ (j + 6) * (∑ i, (t i : ℝ)) := by rw [pow_add]; unfold L X; ring
    _ ≤ (r : ℝ) * (c * (1500 * L) * X ^ δ) := hsum
    _ ≤ L ^ 4 * (c * (L * L) * X ^ δ) :=
      mul_le_mul hr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hp.le) hc) hx)
        (by positivity) (by positivity)
    _ = L ^ 6 * (c * X ^ δ) := by ring

theorem schedule_cost (F : ScaledSolver.{u}) (args : List Expr) (B : ℝ) (b d : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type v} {W : Type w} {E : Type e} {X : Type x} [DecidableEq E] [Fintype E]
        {k l : ℕ} {P : ScaledModel E X k l} {G : LGraph V E} {H : LGraph W E}
        (Q : ScaledSchedule.{u,v,w,e,x} P G H N) (a : X → ℤ), Q.Small a b d B →
        ∀ c : ℝ, 0 ≤ c → (∀ ξ : X → Fin (perturbRange N b), ∀ s,
          (localSize (Q.build (perturb a N ξ) s).input : ℝ) ≤ c * (1500 * Real.log ((N : ℝ) + 2))) →
        ∀ τ : ScaledInput X (scaledAlphabet k l N) N b A,
          ∃ t : Fin (scaledRounds N b A) → ℕ,
            Real.log ((N : ℝ) + 2) ^ j * (∑ i, (t i : ℝ)) ≤ c * ((N : ℝ) + 2) ^ δ ∧
            Q.Receipts F args D a τ t := by
  let q := b + d + 8 + 1
  let D := F.c * (2 * (q + 2) + 16)
  refine ⟨D, ?_⟩
  intro j δ hδ
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [Ram.charge_time F.program args F.c F.K F.ε F.tends B q (j+6) hδ,
    parameters_of_fits B q, scaledRounds_eventually b d,Ram.available_eventually B q,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1500)]
      with N htime hs hr hav hL
  intro A hA V W E X _ _ k l P G H Q a fit c hc hsize τ
  let w := perturb a N τ.1
  let L := Q.plan F w
  let C (i : Fin (scaledRounds N b A)) := Q.build w (L.state τ.2 i.val)
  have each (i : Fin (scaledRounds N b A)) : ∃ t : ℕ,
      Real.log ((N : ℝ) + 2) ^ (j + 6) * t ≤ c * (1500 * Real.log ((N : ℝ) + 2)) *
        ((N : ℝ) + 2) ^ δ ∧ (C i).Billed F args D t := by
    obtain ⟨t, hb, hrun⟩ := (F.solve (C i).net).property.2
    have hf : Fits N B q (C i).input := fit τ.1 _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs _ hf
    have hv : (C i).input.IsValid := (C i).net.toInstance_valid _ _
    have hw := word_bound F.c N (q+2) _ (encoding_bound _ hv _ h₁ h₂ h₃ h₄)
    exact ⟨_,(htime _ hv hf t hb).trans (mul_le_mul_of_nonneg_right (hsize τ.1 _)
      (Real.rpow_nonneg (by positivity) _)),(C i).billed F args (hav _ hv hf)
        (Ram.controlled_of_run (hrun (fun _ => false)) h₁ h₂ h₃ h₄) ⟨hw, hrun⟩⟩
  choose t htotal hrun using each
  exact ⟨t,local_total hc hL (hr A hA) t htotal,hrun⟩

theorem split_local_calls (F : ScaledSolver.{max v e}) (args : List Expr) (b d : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type v} {E : Type e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LGraph V E) (hG : G.Loopless) (hN : Fintype.card (E ⊕ E) ≤ N)
        {k l : ℕ} (hk : 0 < k) (hl : 0 < l), k ≤ N → l ≤ N →
        ∀ (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A,
          ∃ t : Fin (scaledRounds N b A) → ℕ,
            Real.log ((N : ℝ) + 2) ^ j * (∑ i, (t i : ℝ)) ≤
              (Fintype.card E + 1 : ℝ) * ((N : ℝ) + 2) ^ δ ∧
            (G.splitSchedule hG hN hk hl).Receipts F args D (Sum.elim a a) τ t := by
  obtain ⟨D,hD⟩ := schedule_cost.{max v e,v,v,e,e} F args (15*48) b d
  refine ⟨D,fun j δ hδ => ?_⟩
  filter_upwards [hD j δ hδ,eventually_ge_atTop 2] with N h hn
  intro A hA V E _ _ _ _ G hG hN k l hk hl hu hv a ha τ
  have fit := G.splitSchedule_small hG hN hk hl hn hu hv hA (Sum.elim a a)
    (by rintro (i | i) <;> exact ha i) b
  refine h A hA _ _ fit _ (by positivity) ?_ τ
  intro ξ s
  exact (G.splitSchedule_size hG hN hk hl hn _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))) (by positivity))

end ScaledSolver
end GraphicMI
