module

public import GraphicMI.Graph

/-!
# Extending a labelled forest to a spanning forest

A cut missing the current forest but crossing an extra edge can be
used to correct each old isolating cut by symmetric difference.
The extension and rank lemmas also work on an arbitrary restriction.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} {G : LGraph V E} {S T J : Finset E}

theorem Forest.insert_of_not_spans [DecidableEq E] (hS : G.Forest S) {e : E}
    (he : ¬ G.Spans S e) : G.Forest (insert e S) := by
  unfold Spans at he
  obtain ⟨d, hd⟩ := not_forall.mp he
  obtain ⟨hdS, hde⟩ := Classical.not_imp.mp hd
  replace hde := not_not.mp hde
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact ⟨d, hde, fun j hj hji => hdS _ ((Finset.mem_insert.mp hj).resolve_left hji)⟩
  obtain ⟨c, hci, hc⟩ := hS i hi
  by_cases hce : G.Cross c e
  · refine ⟨fun v => xor (c v) (d v), ?_, ?_⟩
    · rw [cross_xor]
      exact fun h => hdS i hi (h.mp hci)
    · intro j hj hji
      rw [cross_xor, not_not]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact iff_of_true hce hde
      · exact iff_of_false (hc j hj hji) (hdS j hj)
  · refine ⟨c, hci, ?_⟩
    intro j hj hji
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hce
    · exact hc j hj hji

theorem Forest.extend_on (hS : G.Forest S) (hSJ : S ⊆ J) :
    ∃ T, S ⊆ T ∧ T ⊆ J ∧ G.Forest T ∧ ∀ e ∈ J, G.Spans T e := by
  classical
  let candidates := J.powerset.filter fun T => S ⊆ T ∧ G.Forest T
  have mem (T : Finset E) : T ∈ candidates ↔ T ⊆ J ∧ S ⊆ T ∧ G.Forest T := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨T, hT, hmax⟩ := candidates.exists_max_image Finset.card
    ⟨S, (mem S).mpr ⟨hSJ, Finset.Subset.refl _, hS⟩⟩
  obtain ⟨hTJ, hST, hF⟩ := (mem T).mp hT
  refine ⟨T, hST, hTJ, hF, ?_⟩
  intro e he
  by_contra h
  have hout : e ∉ T := fun heT => h fun _ hc => hc e heT
  have hle := hmax (insert e T) ((mem _).mpr
    ⟨Finset.insert_subset he hTJ, hST.trans (Finset.subset_insert _ _), hF.insert_of_not_spans h⟩)
  rw [Finset.card_insert_of_notMem hout] at hle
  exact Nat.not_succ_le_self _ hle

theorem rank_eq_of_spanning_on (hTJ : T ⊆ J) (hF : G.Forest T)
    (hspan : ∀ e ∈ J, G.Spans T e) : G.rank J = T.card := by
  classical
  refine le_antisymm (G.rank_le ?_) ?_
  · intro S hSJ hS
    exact G.card_le_of_cuts hS G T (fun c hc e he => hspan e (hSJ he) c hc)
  · unfold rank
    exact (le_of_eq (ite_eq_left hF).symm).trans (Finset.le_sup
      (f := fun S => if G.Forest S then S.card else 0) (Finset.mem_powerset.mpr hTJ))

variable [Fintype E]

theorem Forest.extend (hS : G.Forest S) : ∃ T, S ⊆ T ∧ G.SpanningForest T := by
  obtain ⟨T, hST, _, hT, hspan⟩ := hS.extend_on (Finset.subset_univ S)
  exact ⟨T, hST, hT, fun e => hspan e (Finset.mem_univ _)⟩

theorem exists_spanningForest (G : LGraph V E) : ∃ T, G.SpanningForest T := by
  have h : G.Forest ∅ := by simp [Forest]
  obtain ⟨T, _, hT⟩ := h.extend
  exact ⟨T, hT⟩

theorem rank_eq_of_spanningForest (hT : G.SpanningForest T) :
    G.rank Finset.univ = T.card :=
  rank_eq_of_spanning_on (Finset.subset_univ _) hT.1 (fun e _ => hT.2 e)

end GraphicMI.LGraph
