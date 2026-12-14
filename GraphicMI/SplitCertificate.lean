module

public import GraphicMI.SplitCut
public import GraphicMI.ScaledAcceptance

/-!
# Tight rank and dense vertex certificates from the last root circulation

Lemma 29 and Remark 30 for the saved split network. The relaxed flow
itself suffices to prove a strict density inequality. Acceptance upgrades
the rank bound from that same cut to an equality.
-/

@[expose] public section

namespace GraphicMI.Gates.Realization

open ScaledSplit

variable {V E O D O' D' : Type*} {G : LGraph V E}
  {L : Gates E O D} {R : Gates E O' D'} (H : L.Realization G)
  [Fintype E] [DecidableEq E] [Fintype O] [Fintype D] [DecidableEq O] [DecidableEq D]
  [Fintype O'] [Fintype D'] [DecidableEq O'] [DecidableEq D']
  {M N r u v : ℕ}

set_option synthInstance.maxSize 1024

include H in
private theorem branch_cut {J : Finset E} {S : Finset (Node E O D)} (hs : sink ∉ S)
    (hj : ∀ e ∈ J, input e ∈ S)
    (hc : MaxFlow.cut fromNode L.toNode (L.capacity u M) S < M) :
    u * G.rank J ≤ MaxFlow.cut fromNode L.toNode (L.capacity u M) S := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (H.cut_bound hs (L.small_cut hc) hj)).trans
    (L.crossing_le_cut S u M)

include H in
/-- The two projected cuts together yield (23). -/
theorem split_cut_bound (H' : R.Realization G) (w : E ⊕ E → ℤ)
    (S : Finset ((E ⊕ Unit) ⊕ Node E O D ⊕ Node E O' D'))
    (hs : .inl (.inr ()) ∈ S) (ht : .inr (.inr sink) ∉ S)
    (hc : let P := ScaledSplit.network (L.network u M) (R.network v M) M w
          MaxFlow.cut P.tail P.head P.cap S < M) :
    let P := ScaledSplit.network (L.network u M) (R.network v M) M w
    let J := testSet (L.network u M) (R.network v M) S
    Fintype.card E - J.card + (u + v) * G.rank J ≤ MaxFlow.cut P.tail P.head P.cap S := by
  let J := testSet (L.network u M) (R.network v M) S
  obtain ⟨hx, hy, h⟩ := project_cut (L.network u M) (R.network v M) S
    (M := M) (w := w) hs ht hc
  have hl := h.trans_lt hc
  have hcl : MaxFlow.cut (L.network u M).tail (L.network u M).head
      (L.network u M).cap S.toRight.toLeft < M := by omega
  have hcr : MaxFlow.cut (R.network v M).tail (R.network v M).head
      (R.network v M).cap S.toRight.toRight < M := by omega
  have l := H.branch_cut (J := J) (u := u) hx (fun _ he => (Finset.mem_filter.mp he).2.1) hcl
  have r := H'.branch_cut (J := J) (u := v) hy (fun _ he => (Finset.mem_filter.mp he).2.2) hcr
  dsimp only
  rw [Nat.add_mul, ← Nat.add_assoc]
  exact (Nat.add_le_add (Nat.add_le_add le_rfl l) r).trans h

variable {g : ScaledSplit.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ}

include H in
/-- Start from a saved optimal split circulation with perturbed unit
profits. The witness includes the actual tight separating cut. -/
theorem split_saved_cut (H' : R.Realization G) (hM : Fintype.card E ≤ M)
    (hN : Fintype.card (E ⊕ E) ≤ N) (ξ : E ⊕ E → Fin r)
    (hg : (ScaledSplit.network (L.network u M) (R.network v M) M
      (perturb (fun _ => 1) N ξ)).Minimizes g)
    (hh : (Coupling.selected g).card < Fintype.card E) :
    ∃ S : Finset ((E ⊕ Unit) ⊕ Node E O D ⊕ Node E O' D'),
      let P := ScaledSplit.network (L.network u M) (R.network v M) M (perturb (fun _ => 1) N ξ)
      let J := testSet (L.network u M) (R.network v M) S
      .inl (.inr ()) ∈ S ∧ .inr (.inr sink) ∉ S ∧
      MaxFlow.cut P.tail P.head P.cap S = (Coupling.selected g).card ∧
      Fintype.card E - J.card + (u + v) * G.rank J ≤ (Coupling.selected g).card := by
  obtain ⟨S, hs, ht, he⟩ := Coupling.cardinality_cut (choice E)
    (branches (L.network u M) (R.network v M) M) (M := M) hN ξ g hg (hh.trans_le hM)
  exact ⟨S, hs, ht, he, (H.split_cut_bound H' (u := u) (v := v)
    (perturb (fun _ => 1) N ξ) S hs ht (he.trans_lt (hh.trans_le hM))).trans_eq he⟩

include H in
/-- Remark 30, before recursive verification. -/
theorem split_dense [Fintype V] [DecidableEq V] (H' : R.Realization G)
    (hG : G.Loopless) (hM : Fintype.card E ≤ M)
    (hN : Fintype.card (E ⊕ E) ≤ N) (ξ : E ⊕ E → Fin r)
    (hg : (ScaledSplit.network (L.network u M) (R.network v M) M
      (perturb (fun _ => 1) N ξ)).Minimizes g)
    (hh : (Coupling.selected g).card < Fintype.card E) :
    ∃ U, G.Dense (u + v) U := by
  obtain ⟨_, _, _, _, hc⟩ := H.split_saved_cut H' hM hN ξ hg hh
  obtain ⟨U, _, hu⟩ := G.dense_of_deficiency hG hc hh
  exact ⟨U, hu⟩

include H in
/-- Lemma 29(i). For an accepted split the selected labels attain the
upper bound (21) read from the cut. -/
theorem split_certificate (H' : R.Realization G) (hM : Fintype.card E ≤ M)
    (hN : Fintype.card (E ⊕ E) ≤ N) (ξ : E ⊕ E → Fin r)
    (hg : (ScaledSplit.network (L.network u M) (R.network v M) M
      (perturb (fun _ => 1) N ξ)).Minimizes g)
    (hp : G.Packing (u + v) (labels (Coupling.selected g)))
    (hh : (labels (Coupling.selected g)).card < Fintype.card E) :
    ∃ S : Finset ((E ⊕ Unit) ⊕ Node E O D ⊕ Node E O' D'),
      let P := ScaledSplit.network (L.network u M) (R.network v M) M (perturb (fun _ => 1) N ξ)
      let J := testSet (L.network u M) (R.network v M) S
      .inl (.inr ()) ∈ S ∧ .inr (.inr sink) ∉ S ∧
      MaxFlow.cut P.tail P.head P.cap S = (labels (Coupling.selected g)).card ∧
      (labels (Coupling.selected g)).card = Fintype.card E - J.card + (u + v) * G.rank J := by
  have hchoice := (Coupling.decode (choice E) (branches (L.network u M) (R.network v M) M)
    M (perturb (fun _ => 1) N ξ) g hg.1).1
  have hd := choice_iff.mp ⟨_, hchoice⟩
  have he : (labels (Coupling.selected g)).card = (Coupling.selected g).card := by
    rw [labels, Finset.card_union_of_disjoint hd, Finset.card_toLeft_add_card_toRight]
  obtain ⟨S, hs, ht, heq, hc⟩ := H.split_saved_cut H' hM hN ξ hg (he.symm.trans_lt hh)
  refine ⟨S, hs, ht, heq.trans he.symm, le_antisymm ?_ (hc.trans_eq he.symm)⟩
  have h := hp.card_le_certificate (Finset.subset_univ _)
    (testSet (L.network u M) (R.network v M) S)
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h

end GraphicMI.Gates.Realization
