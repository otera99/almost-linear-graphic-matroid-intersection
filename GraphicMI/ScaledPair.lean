module

public import GraphicMI.ScaledTurn
public import GraphicMI.RestrictPacking

/-!
# Common packings on two graphs (Corollary 4)

The optimization trial uses the two concrete centroid networks. This
mathematical verifier tests membership in each packing family directly.
The proof of the trial bound also applies when a separate procedure
constructs the two partitions.
-/

@[expose] public section

namespace GraphicMI

variable {V W E : Type*} [Fintype E] [DecidableEq E] {k l N : ℕ}

namespace ScaledTurn

set_option synthInstance.maxSize 1024 in
noncomputable def pair {O D O' D' R R' : Type*}
    [Fintype O] [Fintype D] [Fintype O'] [Fintype D']
    [DecidableEq O] [DecidableEq D] [DecidableEq O'] [DecidableEq D']
    {G : LGraph V E} {H : LGraph W E} {L : Gates E O D} {L' : Gates E O' D'}
    {A : L.Realization G} {B : L'.Realization H}
    {s : ScaledState G H} (U : Gates.Layout R A s.1.val (classBudget N))
    (U' : Gates.Layout R' B s.2.val (classBudget N))
    (hN : Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l)
    (w : E → ℤ) {g : Coupling.Arc E (Gates.Arc E O D) (Gates.Arc E O' D') → ℕ}
    (hg : (Coupling.network (L.network k N) (L'.network l N) N w).Minimizes g) :
    ScaledTurn (ScaledModel.pair G H k l) w N s :=
  let h := A.scaled_optimal B hN hg
  of_routes hk hl U U' (Coupling.selected g) ⟨trivial, fun J hj => h.2.2 J hj.1 hj.2⟩ h.1 h.2.1

end ScaledTurn

namespace LGraph

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : LGraph V E) (H : LGraph W E)

section Loopless
variable (hG : G.Loopless) (hH : H.Loopless) (hN : Fintype.card E ≤ N)
  (hk : 0 < k) (hl : 0 < l)

set_option synthInstance.maxSize 8192 in
noncomputable def pairTurn (w : E → ℤ) (s : ScaledState G H) :
    ScaledTurn (ScaledModel.pair G H k l) w N s := by
  let L := (G.treeCuts s.1.property).placement hG (s.1.val.card_le_univ.trans hN)
  let R := (H.treeCuts s.2.property).placement hH (s.2.val.card_le_univ.trans hN)
  have solve := (Coupling.network (L.gates.network k N) (R.gates.network l N) N w).minimizer_exists
  exact ScaledTurn.pair (s := s) L.layout R.layout hN hk hl w (Classical.choose_spec solve)

noncomputable def pairPlan (w : E → ℤ) :
    ScaledPlan (ScaledModel.pair G H k l) (ScaledState G H) w (scaledStep N)
      (scaledAlphabet k l N) :=
  ScaledTurn.plan hk hl (fun s => ⟨s.1.property.1, s.2.property.1⟩)
    (G.pairTurn H hG hH hN hk hl w)

noncomputable def pairRun (a : E → ℤ) (b A : ℕ)
    (τ : ScaledInput E (scaledAlphabet k l N) N b A) : Finset E :=
  ScaledPlan.run (G.pairPlan H hG hH hN hk hl) a b A τ

variable (a : E → ℤ) {b A : ℕ}

theorem pairRun_dominates (τ : ScaledInput E (scaledAlphabet k l N) N b A)
    (I : Finset E) (hI : G.Packing k I ∧ H.Packing l I) :
    (∑ e ∈ I, a e) ≤ ∑ e ∈ G.pairRun H hG hH hN hk hl a b A τ, a e :=
  ScaledPlan.dominates (G.pairPlan H hG hH hN hk hl) a hN τ I hI

theorem pairRun_miss (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (∑ τ : ScaledInput E (scaledAlphabet k l N) N b A,
      (miss (fun I => G.Packing k I ∧ H.Packing l I) (perturb a N τ.1)
        (G.pairRun H hG hH hN hk hl a b A τ) : ℝ)) /
      (Fintype.card (ScaledInput E (scaledAlphabet k l N) N b A) : ℝ) ≤ 1 / (N : ℝ) ^ b :=
  ScaledPlan.miss_bound (G.pairPlan H hG hH hN hk hl) a (scaledAlphabet_pos hk hl N) hN hn hA b

open Classical in
theorem pairRun_failures (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (Finset.univ.filter fun τ : ScaledInput E (scaledAlphabet k l N) N b A =>
      ¬ (G.Packing k (G.pairRun H hG hH hN hk hl a b A τ) ∧
         H.Packing l (G.pairRun H hG hH hN hk hl a b A τ))).card * N ^ b ≤
      Fintype.card (ScaledInput E (scaledAlphabet k l N) N b A) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  have hp := ScaledPlan.rejections (G.pairPlan H hG hH hN hk hl) a hN hn hA b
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

end Loopless

section General
variable (hN : Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l) {a : E → ℤ} {b A : ℕ}

/-- An optimization trial with exact membership testing after deleting
every edge that is a loop on either side. -/
noncomputable def commonPacking (a : E → ℤ) (b A : ℕ) :
    ScaledInput (G.Live H) (scaledAlphabet k l N) N b A → Option (Finset E) :=
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let plan := L.pairPlan R (G.left_loopless H) (G.right_loopless H) ((G.live_card H).trans hN) hk hl
  G.restore H (ScaledPlan.attempt plan (G.liveProfit H a) b A)

theorem commonPacking_exact (τ : ScaledInput (G.Live H) (scaledAlphabet k l N) N b A)
    {I : Finset E} (h : G.commonPacking H hN hk hl a b A τ = some I) :
    G.CommonPackingOptimum H k l a I := by
  apply G.restore_packing_exact H (attempt :=
    ScaledPlan.attempt ((G.restrict (G.embed H)).pairPlan (H.restrict (G.embed H))
      (G.left_loopless H) (G.right_loopless H) ((G.live_card H).trans hN) hk hl)
      (G.liveProfit H a) b A) _ τ h
  intro ω J hJ
  obtain ⟨⟨h₁, h₂⟩, hopt⟩ := ScaledPlan.exact _ _ ((G.live_card H).trans hN) ω hJ
  exact ⟨h₁, h₂, hopt⟩

theorem commonPacking_rejections (hn : 0 < N) (hA : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (Finset.univ.filter (fun τ => G.commonPacking H hN hk hl a b A τ = none)).card * N ^ b ≤
      Fintype.card (ScaledInput (G.Live H) (scaledAlphabet k l N) N b A) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  unfold commonPacking
  apply G.restore_rejections H
  exact ScaledPlan.rejections _ _ ((G.live_card H).trans hN) hn (G.liveProfit_le H hA) b

/-- Corollary 4 for integer weights, with exact mathematical membership
testing. Covers arbitrary finite multigraphs, including loops. -/
theorem commonPacking_guarantee [NeZero k] [NeZero l]
    (hsize : 2 ≤ N) (hb : 0 < b) (hA : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.commonPacking H hN hk hl a b A)
      (G.CommonPackingOptimum H k l a) (N ^ b) :=
  Restart.guarantee _ _ (hsize.trans (Nat.le_pow hb))
    (fun τ _ h => G.commonPacking_exact H hN hk hl τ h)
    (G.commonPacking_rejections H hN hk hl (by omega) hA b)

end General
end LGraph
end GraphicMI
