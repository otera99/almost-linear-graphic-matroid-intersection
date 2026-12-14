module

public import GraphicMI.ScaledCalls
public import GraphicMI.ScaledRun
public import GraphicMI.ScaledPair
public import GraphicMI.ScaledSize
import Mathlib.Tactic.Linarith

/-! Instantiating scaled calls with the actual networks from the centroid layout. -/

@[expose] public section

namespace GraphicMI.LGraph

universe v w e
variable {V : Type v} {W : Type w} {E : Type e} [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {k l N b A d : ℕ} (G : LGraph V E) (H : LGraph W E)

section Split

variable (hG : G.Loopless) (hN : Fintype.card (E ⊕ E) ≤ N) (hk : 0 < k) (hl : 0 < l)

set_option synthInstance.maxSize 8192 in
noncomputable def splitSchedule :
    ScaledSchedule.{max v e,v,v,e,e} (ScaledModel.split G k l) G G N where
  hk := hk
  hl := hl
  states s := ⟨s.1.property.1, s.2.property.1⟩
  build w s := by
    have hn : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
    let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hn)
    let R := (G.treeCuts s.2.property).placement hG (s.2.val.card_le_univ.trans hn)
    exact {
      Node := (E ⊕ Unit) ⊕ Gates.Node E ↥s.1.val ((G.treeCuts s.1.property).Site N) ⊕
        Gates.Node E ↥s.2.val ((G.treeCuts s.2.property).Site N)
      Arc := ScaledSplit.Arc E (Gates.Arc E ↥s.1.val ((G.treeCuts s.1.property).Site N))
        (Gates.Arc E ↥s.2.val ((G.treeCuts s.2.property).Site N))
      net := ScaledSplit.network (L.gates.network k N) (R.gates.network l N) N w
      turn := fun _ hg => ScaledTurn.split (s := s) L.layout R.layout hN hk hl w hg }

set_option synthInstance.maxSize 8192 in
theorem splitSchedule_small (hn : 2 ≤ N) (hu : k ≤ N) (hv : l ≤ N)
    (hA : A ≤ N ^ d) (a : E ⊕ E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A) (b : ℕ) :
    (G.splitSchedule hG hN hk hl).Small a b d (15 * 48) := by
  intro ξ s
  have he : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans he)
  let R := (G.treeCuts s.2.property).placement hG (s.2.val.card_le_univ.trans he)
  apply Gates.split_fits L.gates R.gates (Fintype.equivFin _) (Fintype.equivFin _)
    (C := N ^ (b + d + 8)) (by omega) hu hv (perturb_magnitude hn hA a ha ξ)
  · have h : N ≤ N ^ (b + d + 8) := Nat.le_pow (by omega)
    exact (add_le_add_left (Nat.cast_le.mpr h) 2).trans (magnitude_pad hn _)
  · exact magnitude_pad hn _
  · linarith [log_control hn, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  · exact he
  · simpa using s.1.val.card_le_univ.trans he
  · simpa using s.2.val.card_le_univ.trans he
  · exact (G.treeCuts s.1.property).gate_size hn he
  · exact (G.treeCuts s.2.property).gate_size hn he

end Split

section Pair

variable (hG : G.Loopless) (hH : H.Loopless) (hN : Fintype.card E ≤ N)
  (hk : 0 < k) (hl : 0 < l)

set_option synthInstance.maxSize 8192 in
noncomputable def pairSchedule :
    ScaledSchedule.{max v w e,v,w,e,e} (ScaledModel.pair G H k l) G H N where
  hk := hk
  hl := hl
  states s := ⟨s.1.property.1, s.2.property.1⟩
  build w s := by
    let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hN)
    let R := (H.treeCuts s.2.property).placement hH (s.2.val.card_le_univ.trans hN)
    exact {
      Node := Gates.Node E ↥s.1.val ((G.treeCuts s.1.property).Site N) ⊕
        Gates.Node E ↥s.2.val ((H.treeCuts s.2.property).Site N)
      Arc := Coupling.Arc E (Gates.Arc E ↥s.1.val ((G.treeCuts s.1.property).Site N))
        (Gates.Arc E ↥s.2.val ((H.treeCuts s.2.property).Site N))
      net := Coupling.network (L.gates.network k N) (R.gates.network l N) N w
      turn := fun _ hg => ScaledTurn.pair (s := s) L.layout R.layout hN hk hl w hg }

set_option synthInstance.maxSize 8192 in
theorem pairSchedule_small (hn : 2 ≤ N) (hu : k ≤ N) (hv : l ≤ N)
    (hA : A ≤ N ^ d) (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A) (b : ℕ) :
    (G.pairSchedule H hG hH hN hk hl).Small a b d (13 * 48) := by
  intro ξ s
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hN)
  let R := (H.treeCuts s.2.property).placement hH (s.2.val.card_le_univ.trans hN)
  apply Gates.coupling_fits L.gates R.gates (Fintype.equivFin _) (Fintype.equivFin _)
    (C := N ^ (b + d + 8)) (by omega) hu hv (perturb_magnitude hn hA a ha ξ)
  · have h : N ≤ N ^ (b + d + 8) := Nat.le_pow (by omega)
    exact (add_le_add_left (Nat.cast_le.mpr h) 2).trans (magnitude_pad hn _)
  · exact magnitude_pad hn _
  · linarith [log_control hn, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  · exact hN
  · simpa using s.1.val.card_le_univ.trans hN
  · simpa using s.2.val.card_le_univ.trans hN
  · exact (G.treeCuts s.1.property).gate_size hn hN
  · exact (H.treeCuts s.2.property).gate_size hn hN

end Pair
end GraphicMI.LGraph
