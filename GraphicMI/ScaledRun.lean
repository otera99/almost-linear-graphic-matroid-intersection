module

public import GraphicMI.ScaledTurn

/-!
# Single split on the centroid routing networks (Lemma 27)

This mathematical version chooses a minimizing integral circulation by
finiteness. The per-round lemma also accepts any other certified optimum.
All random choices, including the two perturbations of a label, are part
of a single finite tape.
-/

@[expose] public section

namespace GraphicMI

variable {V E : Type*} [Fintype E] [DecidableEq E] {k l N : ℕ}

namespace ScaledTurn

set_option synthInstance.maxSize 1024 in
noncomputable def split {O D O' D' R R' : Type*}
    [Fintype O] [Fintype D] [Fintype O'] [Fintype D']
    [DecidableEq O] [DecidableEq D] [DecidableEq O'] [DecidableEq D']
    {G : LGraph V E} {L : Gates E O D} {L' : Gates E O' D'}
    {A : L.Realization G} {B : L'.Realization G}
    {s : ScaledState G G} (U : Gates.Layout R A s.1.val (classBudget N))
    (U' : Gates.Layout R' B s.2.val (classBudget N))
    (hN : Fintype.card (E ⊕ E) ≤ N) (hk : 0 < k) (hl : 0 < l)
    (w : E ⊕ E → ℤ) {g : ScaledSplit.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ}
    (hg : (ScaledSplit.network (L.network k N) (L'.network l N) N w).Minimizes g) :
    ScaledTurn (ScaledModel.split G k l) w N s :=
  let h := A.split_optimal B hN hg
  of_routes hk hl U U' (Coupling.selected g) ⟨h.1, h.2.2.2⟩ h.2.1 h.2.2.1

end ScaledTurn

namespace LGraph

variable [Fintype V] [DecidableEq V] (G : LGraph V E) (hG : G.Loopless)
  (hN : Fintype.card (E ⊕ E) ≤ N) (hk : 0 < k) (hl : 0 < l)

set_option synthInstance.maxSize 8192 in
noncomputable def splitTurn (w : E ⊕ E → ℤ) (s : ScaledState G G) :
    ScaledTurn (ScaledModel.split G k l) w N s := by
  have hn : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hn)
  let R := (G.treeCuts s.2.property).placement hG (s.2.val.card_le_univ.trans hn)
  have solve := (ScaledSplit.network (L.gates.network k N) (R.gates.network l N) N w).minimizer_exists
  exact ScaledTurn.split (s := s) L.layout R.layout hN hk hl w (Classical.choose_spec solve)

noncomputable def splitPlan (w : E ⊕ E → ℤ) :
    ScaledPlan (ScaledModel.split G k l) (ScaledState G G) w (scaledStep N)
      (scaledAlphabet k l N) :=
  ScaledTurn.plan hk hl (fun s => ⟨s.1.property.1, s.2.property.1⟩)
    (G.splitTurn hG hN hk hl w)

noncomputable def splitRun (a : E → ℤ) (b A : ℕ)
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) : Finset (E ⊕ E) :=
  ScaledPlan.run (G.splitPlan hG hN hk hl) (Sum.elim a a) b A τ

variable (a : E → ℤ) {b A : ℕ}

theorem splitRun_disjoint (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :
    Disjoint (G.splitRun hG hN hk hl a b A τ).toLeft (G.splitRun hG hN hk hl a b A τ).toRight :=
  ScaledPlan.valid (G.splitPlan hG hN hk hl) (Sum.elim a a) τ

/-- This comparison holds on every tape, including failed isolation. -/
theorem splitRun_dominates (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A)
    (I : Finset E) (hI : G.Packing (k + l) I) :
    (∑ e ∈ I, a e) ≤ ∑ e ∈ ((G.splitRun hG hN hk hl a b A τ).toLeft ∪
      (G.splitRun hG hN hk hl a b A τ).toRight), a e := by
  obtain ⟨J, hj, rfl⟩ := ScaledSplit.packing_iff_legal.mp hI
  have h := ScaledPlan.dominates (G.splitPlan hG hN hk hl) (Sum.elim a a) hN τ J hj
  erw [ScaledSplit.profit a hj.1, ScaledSplit.profit a (G.splitRun_disjoint hG hN hk hl a τ)] at h
  exact h

/-- The full event in Lemma 27, including uniqueness for the perturbed objective. -/
theorem splitRun_miss (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (∑ τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A,
      (miss (ScaledSplit.Legal G k l) (perturb (Sum.elim a a) N τ.1)
        (G.splitRun hG hN hk hl a b A τ) : ℝ)) /
      (Fintype.card (ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) : ℝ) ≤
      1 / (N : ℝ) ^ b :=
  ScaledPlan.miss_bound (G.splitPlan hG hN hk hl) (Sum.elim a a) (scaledAlphabet_pos hk hl N)
    hN hn (by rintro (e | e) <;> exact hA e) b

open Classical in
/-- Counting form used by the recursive packing procedure. -/
theorem splitRun_failures (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (Finset.univ.filter fun τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A =>
      ¬ ScaledSplit.Legal G k l (G.splitRun hG hN hk hl a b A τ)).card * N ^ b ≤
      Fintype.card (ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  have hp := ScaledPlan.rejections (G.splitPlan hG hN hk hl) (Sum.elim a a) hN hn
    (A := A) (by rintro (e | e) <;> exact hA e) b
  refine le_trans (le_of_eq ?_) hp
  congr 2
  apply Finset.filter_congr
  intro τ _
  unfold ScaledPlan.attempt
  split
  · rename_i h
    exact iff_of_false (not_not_intro h) (by simp)
  · rename_i h
    exact iff_of_true h rfl

end LGraph

end GraphicMI
