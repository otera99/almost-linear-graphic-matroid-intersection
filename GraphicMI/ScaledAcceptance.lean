module

public import GraphicMI.ScaledSplit
public import GraphicMI.Perturbation

/-!
# Deterministic optimality on acceptance for §7 and §9

Comparison with the last circulation suffices. The test checks a packing
of the output union, so it need not reconstruct the root's exact split.
On the two-graph problem it checks one packing on each side.
-/

@[expose] public section

namespace GraphicMI

namespace ScaledSplit

variable {V E : Type*} [DecidableEq E] {u v : ℕ}

def Legal (G : LGraph V E) (u v : ℕ) (F : Finset (E ⊕ E)) : Prop :=
  Disjoint F.toLeft F.toRight ∧ G.Packing u F.toLeft ∧ G.Packing v F.toRight

def labels (F : Finset (E ⊕ E)) := F.toLeft ∪ F.toRight

theorem legal_mono {G : LGraph V E} {F J : Finset (E ⊕ E)} (h : J ⊆ F)
    (hf : Legal G u v F) : Legal G u v J :=
  ⟨hf.1.mono (Finset.toLeft_subset_toLeft h) (Finset.toRight_subset_toRight h),
    hf.2.1.mono (Finset.toLeft_subset_toLeft h), hf.2.2.mono (Finset.toRight_subset_toRight h)⟩

theorem packing_iff_legal {G : LGraph V E} {I : Finset E} :
    G.Packing (u + v) I ↔ ∃ F, Legal G u v F ∧ labels F = I := by
  rw [LGraph.packing_add_iff]
  constructor
  · rintro ⟨A, B, hd, rfl, ha, hb⟩
    exact ⟨A.disjSum B, by simp [Legal, hd, ha, hb], by simp [labels]⟩
  · rintro ⟨F, ⟨hd, ha, hb⟩, rfl⟩
    exact ⟨_, _, hd, rfl, ha, hb⟩

theorem profit (a : E → ℤ) {F : Finset (E ⊕ E)} (hd : Disjoint F.toLeft F.toRight) :
    (∑ x ∈ F, Sum.elim a a x) = ∑ e ∈ labels F, a e := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, labels, Finset.sum_union hd]
  rfl

variable [Fintype E] {G : LGraph V E} {N r : ℕ}

/-- This comparison is independent of the probability of isolation. -/
theorem dominates_packing (a : E → ℤ) (hN : Fintype.card (E ⊕ E) ≤ N)
    (ξ : E ⊕ E → Fin r) {F : Finset (E ⊕ E)} (hd : Disjoint F.toLeft F.toRight)
    (h : ∀ J, Legal G u v J →
      (∑ x ∈ J, perturb (Sum.elim a a) N ξ x) ≤ ∑ x ∈ F, perturb (Sum.elim a a) N ξ x)
    (I : Finset E) (hi : G.Packing (u + v) I) :
    (∑ e ∈ I, a e) ≤ ∑ e ∈ labels F, a e := by
  obtain ⟨J, hj, rfl⟩ := packing_iff_legal.mp hi
  rw [← profit a hd, ← profit a hj.1]
  exact optimal_of_perturb (Sum.elim a a) hN ξ (h J hj)

end ScaledSplit

namespace Gates.Realization

open ScaledSplit

variable {V W E O D O' D' : Type*} {G : LGraph V E} {G' : LGraph W E}
  {L : Gates E O D} {R : Gates E O' D'} (H : L.Realization G)
  [Fintype E] [DecidableEq E] [Fintype O] [Fintype D] [DecidableEq O] [DecidableEq D]
  [Fintype O'] [Fintype D'] [DecidableEq O'] [DecidableEq D']
  {M N r u v : ℕ}

set_option synthInstance.maxSize 1024

include H in
/-- Lemma 27, deterministic part, for any two realized branch networks. -/
theorem split_optimal (H' : R.Realization G) (hM : Fintype.card (E ⊕ E) ≤ M)
    {w : E ⊕ E → ℤ} {g : ScaledSplit.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ}
    (hg : (ScaledSplit.network (L.network u M) (R.network v M) M w).Minimizes g) :
    Disjoint (Coupling.selected g).toLeft (Coupling.selected g).toRight ∧
    (L.network u M).Routes (Coupling.selected g).toLeft (left g) ∧
    (R.network v M).Routes (Coupling.selected g).toRight (right g) ∧
    ∀ F, Legal G u v F → (∑ x ∈ F, w x) ≤ ∑ x ∈ Coupling.selected g, w x := by
  obtain ⟨hd, hl, hr, h⟩ := optimal _ _ hM hg
  refine ⟨hd, hl, hr, fun F hf => h F hf.1 ?_ ?_⟩
  · exact H.route_packing (Finset.card_toLeft_le.trans (F.card_le_univ.trans hM)) hf.2.1
  · exact H'.route_packing (Finset.card_toRight_le.trans (F.card_le_univ.trans hM)) hf.2.2

include H in
/-- Theorem 3, optimality on acceptance for integer profits. The verified
packing can be grouped differently from the last circulation. -/
theorem split_accept (H' : R.Realization G) (hM : Fintype.card (E ⊕ E) ≤ M)
    (a : E → ℤ) (hN : Fintype.card (E ⊕ E) ≤ N) (ξ : E ⊕ E → Fin r)
    {g : ScaledSplit.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ}
    (hg : (ScaledSplit.network (L.network u M) (R.network v M) M
      (perturb (Sum.elim a a) N ξ)).Minimizes g)
    (hcheck : G.Packing (u + v) (labels (Coupling.selected g))) :
    ∃ F, F = labels (Coupling.selected g) ∧ G.Packing (u + v) F ∧
      ∀ I, G.Packing (u + v) I → (∑ e ∈ I, a e) ≤ ∑ e ∈ F, a e := by
  obtain ⟨hd, _, _, h⟩ := H.split_optimal H' hM hg
  exact ⟨_, rfl, hcheck, dominates_packing a hN ξ hd h⟩

include H in
/-- Corollary 4, optimality on acceptance for integer weights. -/
theorem scaled_accept (H' : R.Realization G') (hM : Fintype.card E ≤ M)
    (a : E → ℤ) (hN : Fintype.card E ≤ N) (ξ : E → Fin r)
    {g : Coupling.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ}
    (hg : (Coupling.network (L.network u M) (R.network v M) M (perturb a N ξ)).Minimizes g)
    (h₁ : G.Packing u (Coupling.selected g)) (h₂ : G'.Packing v (Coupling.selected g)) :
    ∃ F, F = Coupling.selected g ∧ G.Packing u F ∧ G'.Packing v F ∧
      ∀ I, G.Packing u I → G'.Packing v I → (∑ e ∈ I, a e) ≤ ∑ e ∈ F, a e := by
  obtain ⟨_, _, h⟩ := H.scaled_optimal H' hM hg
  exact ⟨_, rfl, h₁, h₂, fun I hi hi' => optimal_of_perturb a hN ξ (h I hi hi')⟩

end Gates.Realization

end GraphicMI
