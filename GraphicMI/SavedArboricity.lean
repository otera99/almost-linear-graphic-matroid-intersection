module

public import GraphicMI.SavedSearch
public import GraphicMI.SavedRoot

/-!
# Theorem 2 with the saved rank witness

The concrete maximum-packing trial first deletes loops. For a loopless
input its surviving label embedding is bijective, hence lifting the
test set of the last root flow preserves the rank certificate verbatim.
Only successful recursive verifications reach the report.
-/

@[expose] public section

namespace GraphicMI.LGraph

set_option synthInstance.maxSize 2048

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  (G : LGraph V E) {k N b A n : ℕ}

omit [Fintype V] [DecidableEq E] in
theorem live_card_eq (hg : G.Loopless) : Fintype.card (G.Live G) = Fintype.card E :=
  Fintype.card_congr (Equiv.ofBijective (G.embed G)
    ⟨(G.embed G).injective, fun e => ⟨⟨e, hg e, hg e⟩, rfl⟩⟩)

/-- When all labels were packed, the empty test set is tight. -/
def fullRank (k : ℕ) (hn : Fintype.card E ≤ n) : G.SavedRank k n := by
  refine ⟨∅, ?_⟩
  have hf : G.Forest ∅ := by simp [Forest]
  simpa [G.rank_forest hf] using hn

variable (hn : 2 * Fintype.card E ≤ N) (hN : 2 ≤ N) (hg : G.Loopless)

noncomputable def packingAttemptRank (hk : 2 ≤ k) (hK : k ≤ N)
    (τ : G.PackInput k N b A) {B : G.Packed k}
    (h : G.packingAttempt hn (by omega) hK (fun _ => 1) b A τ = some B)
    (hh : B.labels.card < Fintype.card E) : G.SavedRank k B.labels.card := by
  let L := G.restrict (G.embed G)
  let t := L.packTrial (G.left_loopless G) (G.live_double hn) hk hK (fun _ => 1) b A τ.2
  have hm : t.map G.mapPacked = some B := by
    rw [packingAttempt, dite_eq_right (by omega : k ≠ 1)] at h
    exact h
  have ht : t.isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro he
    rw [he] at hm
    contradiction
  let Y := t.get ht
  have hy : t = some Y := (Option.some_get ht).symm
  have heq : Y.labels.card = B.labels.card := by
    rw [hy] at hm
    have he : G.mapPacked Y = B := Option.some.inj hm
    rw [← he]
    simp only [mapPacked, Finset.card_map]
  have hcard := G.live_card_eq hg
  let R := L.packTrialRank (G.left_loopless G) (G.live_double hn) hk hK τ.2 hy
    (heq.trans_lt (hh.trans_eq hcard.symm))
  exact (SavedRank.map (G := G) (G.embed G) hcard R).change rfl heq

/-- Select the appropriate test set for every successful endpoint. -/
noncomputable def queryRank (τ : G.SearchTape N b) {j : ℕ} {B : G.Packed j}
    (h : G.budgetQuery hn τ j = some B) : G.SavedRank j B.labels.card := by
  by_cases hsmall : j ≤ 1
  · exact smallRank hsmall (G.query_max hn hN τ h)
  by_cases hh : B.labels.card < Fintype.card E
  · cases j with
    | zero => omega
    | succ i =>
      rw [budgetQuery] at h
      split at h
      next hi => exact G.packingAttemptRank hn hg (by omega) hi (τ ⟨i, hi⟩) h hh
      next => contradiction
  · exact G.fullRank j (Nat.le_of_not_lt hh)

noncomputable def informed (b : ℕ) : G.Informed (G.SearchTape N b) N b where
  query := G.budgetQuery hn
  maximum := fun τ _ _ h => G.query_max hn hN τ h
  rank := fun τ _ _ h => G.queryRank hn hN hg τ h
  risk := G.slots_risk hn hN b

/-- Theorem 2 with a tight test set and the dense component read from
that set. All rejections, including recursive child failures, are charged. -/
theorem saved_arbor_guarantee (hb : 0 < b) :
    Restart.Guarantee ((G.informed hn hN hg b).attempt hg) SavedArborOutput.Valid (N ^ b) :=
  (G.informed hn hN hg b).guarantee hg (by omega) hN hb

end GraphicMI.LGraph
