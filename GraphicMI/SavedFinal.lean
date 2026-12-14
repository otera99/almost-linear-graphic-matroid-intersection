module

public import GraphicMI.SavedRank
public import GraphicMI.SavedResidual
public import GraphicMI.ScaledImplementation

/-!
# Recovering a rank witness from the last scaled round

Both the finite minimizer and a fixed circulation solver use exactly
the flow of their last call. In each case the residual search supplies
the test set, independently of the outcome of later child checks.
-/

@[expose] public section

namespace GraphicMI

namespace Gates.Realization

open ScaledSplit

variable {V E O D O' D' : Type*} {G : LGraph V E}
  {L : Gates E O D} {R : Gates E O' D'} (H : L.Realization G)
  [Fintype E] [DecidableEq E] [Fintype O] [Fintype D] [DecidableEq O] [DecidableEq D]
  [Fintype O'] [Fintype D'] [DecidableEq O'] [DecidableEq D']
  {N r u v : ℕ}

set_option synthInstance.maxSize 1024 in
noncomputable def residualRank (H' : R.Realization G)
    (hN : Fintype.card (E ⊕ E) ≤ N) (ξ : E ⊕ E → Fin r)
    (g : ScaledSplit.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ)
    (hg : (ScaledSplit.network (L.network u N) (R.network v N) N
      (perturb (Sum.elim (fun _ => 1) (fun _ => 1)) N ξ)).Minimizes g)
    (hh : (labels (Coupling.selected g)).card < Fintype.card E) :
    G.SavedRank (u + v) (labels (Coupling.selected g)).card := by
  have hm : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  let w := perturb (fun _ => 1) N ξ
  let P := ScaledSplit.network (L.network u N) (R.network v N) N w
  let S := P.residualSide g Coupling.back
  refine ⟨testSet (L.network u N) (R.network v N) S, ?_⟩
  have hunit : Sum.elim (fun _ : E => (1 : ℤ)) (fun _ : E => 1) = fun _ => 1 := by
    funext x
    cases x <;> rfl
  rw [hunit] at hg
  have hchoice := (Coupling.decode (choice E)
    (branches (L.network u N) (R.network v N) N) N w g hg.1).1
  have hd := choice_iff.mp ⟨_, hchoice⟩
  have he : (labels (Coupling.selected g)).card = (Coupling.selected g).card := by
    rw [labels, Finset.card_union_of_disjoint hd, Finset.card_toLeft_add_card_toRight]
  have hback := Coupling.back_eq_card (choice E)
    (branches (L.network u N) (R.network v N) N) N w g hg.1
  obtain ⟨T, hs, ht, hc, _⟩ := H.split_saved_cut H' hm hN ξ hg (he.symm.trans_lt hh)
  obtain ⟨hs', ht', htight, _⟩ :=
    P.residual_tight g Coupling.back hg.1 hs ht (hc.trans hback.symm)
  have heq : MaxFlow.cut P.tail P.head P.cap S = (labels (Coupling.selected g)).card :=
    htight.trans (hback.trans he.symm)
  exact (H.split_cut_bound H' (u := u) (v := v) w S hs' ht'
    (heq.trans_lt (hh.trans_le hm))).trans_eq heq

end Gates.Realization

open ScaledSplit
universe v e
variable {V : Type v} {E : Type e} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {k l N b A : ℕ} (G : LGraph V E) (hG : G.Loopless)
  (hN : Fintype.card (E ⊕ E) ≤ N) (hk : 0 < k) (hl : 0 < l)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

/-- Read the residual cut of the final call of the finite trial. -/
noncomputable def LGraph.splitRunRank
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A)
    (hh : (labels (G.splitRun hG hN hk hl (fun _ => 1) b A τ)).card < Fintype.card E) :
    G.SavedRank (k + l) (labels (G.splitRun hG hN hk hl (fun _ => 1) b A τ)).card := by
  let w := perturb (Sum.elim (fun _ => 1) (fun _ => 1)) N τ.1
  let s := (G.splitPlan hG hN hk hl w).state τ.2 (scaledRounds N b A - 1)
  have hn : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hn)
  let R := (G.treeCuts s.2.property).placement hG (s.2.val.card_le_univ.trans hn)
  have solve := (ScaledSplit.network (L.gates.network k N) (R.gates.network l N) N w).minimizer_exists
  exact L.realization.residualRank R.realization hN τ.1 solve.choose solve.choose_spec hh

variable (F : ScaledSolver.{max v e}) in
/-- Read the same flow used for the certified solver's final transition. -/
noncomputable def ScaledSolver.splitRunRank
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A)
    (hh : (labels (F.splitRun G hG hN hk hl (fun _ => 1) b A τ)).card < Fintype.card E) :
    G.SavedRank (k + l) (labels (F.splitRun G hG hN hk hl (fun _ => 1) b A τ)).card := by
  let w := perturb (Sum.elim (fun _ => 1) (fun _ => 1)) N τ.1
  let s := ((G.splitSchedule hG hN hk hl).plan F w).state τ.2 (scaledRounds N b A - 1)
  have hn : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hn)
  let R := (G.treeCuts s.2.property).placement hG (s.2.val.card_le_univ.trans hn)
  let solve := F.solve (ScaledSplit.network (L.gates.network k N) (R.gates.network l N) N w)
  exact L.realization.residualRank R.realization hN τ.1 solve.val solve.property.1 hh

end GraphicMI
