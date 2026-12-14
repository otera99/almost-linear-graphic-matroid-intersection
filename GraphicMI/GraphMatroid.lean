module

public import GraphicMI.Cslib.Frank
public import GraphicMI.Spanning
public import GraphicMI.Split
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Frank's integral weight splitting for labelled multigraphs

The finite-set augmentation axiom follows from the cut counting lemma.
Thus parallel edges and loops need no reduction to simple graphs.
-/

@[expose] public section

namespace GraphicMI

variable {V W E : Type*}

/-- Frank's theorem in the predicate language of the drift analysis. -/
theorem weightSplitting_of_matroids [Finite E] (M₁ M₂ : Matroid E)
    {P Q : Finset E → Prop} (hP : ∀ S : Finset E, M₁.Indep (S : Set E) ↔ P S)
    (hQ : ∀ S : Finset E, M₂.Indep (S : Set E) ↔ Q S) : WeightSplitting P Q := by
  intro w
  obtain ⟨I, u, v, hsum, ⟨hI, hu⟩, ⟨hJ, hv⟩⟩ :=
    Cslib.Frank.frank_weighted_matroid_intersection M₁ M₂ (Set.toFinite _) w
  exact ⟨I, u, v, (hP I).mp hI, (hQ I).mp hJ, hsum,
    fun S hS => hu S ((hP S).mpr hS), fun S hS => hv S ((hQ S).mpr hS)⟩

namespace LGraph

variable [DecidableEq E]

theorem Forest.augment {G : LGraph V E} {S T : Finset E}
    (hS : G.Forest S) (hT : G.Forest T) (hlt : S.card < T.card) :
    ∃ e ∈ T, e ∉ S ∧ G.Forest (insert e S) := by
  by_contra h
  apply Nat.not_le_of_lt hlt
  apply G.card_le_of_cuts hT G S
  intro c hc e he hce
  exact h ⟨e, he, fun hes => hc e hes hce,
    hS.insert_of_not_spans fun hspan => hspan c hc hce⟩

variable (G : LGraph V E) (H : LGraph W E)

def matroid : Matroid E :=
  (IndepMatroid.ofFinset Set.univ G.Forest (by simp [Forest])
    (fun _ _ h hs => h.mono hs) (fun _ _ h h' hlt => h.augment h' hlt)
    (fun _ _ => Set.subset_univ _)).matroid

@[simp] theorem matroid_ground : G.matroid.E = Set.univ := rfl

@[simp] theorem matroid_indep_iff (S : Finset E) :
    G.matroid.Indep (S : Set E) ↔ G.Forest S := by
  simp only [matroid, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]

@[simp] theorem matroid_eRk (S : Finset E) :
    G.matroid.eRk (S : Set E) = (G.rank S : ℕ∞) := by
  have hempty : G.Forest ∅ := by simp [Forest]
  obtain ⟨T, _, hTS, hT, hspan⟩ := hempty.extend_on (Finset.empty_subset S)
  rw [rank_eq_of_spanning_on hTS hT hspan]
  refine le_antisymm (Matroid.eRk_le_iff.mpr ?_) ?_
  · intro I hIS hI
    have fin := S.finite_toSet.subset hIS
    have hi : G.Forest fin.toFinset := (G.matroid_indep_iff _).mp (by simpa using hI)
    rw [← fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (G.card_le_of_cuts hi G T
      (fun c hc e he => hspan e (hIS (fin.mem_toFinset.mp he)) c hc))
  · rw [← Set.encard_coe_eq_coe_finsetCard, ← ((G.matroid_indep_iff T).mpr hT).eRk_eq_encard]
    exact G.matroid.eRk_mono (Finset.coe_subset.mpr hTS)

/-- Edmonds' cardinality certificate, on an arbitrary restriction. -/
theorem common_minmax (S : Finset E) :
    ∃ I U : Finset E, I ⊆ S ∧ U ⊆ S ∧ G.Forest I ∧ H.Forest I ∧
      (∀ J ⊆ S, G.Forest J → H.Forest J → J.card ≤ I.card) ∧
      I.card = G.rank U + H.rank (S \ U) := by
  obtain ⟨I, U, hU, ⟨hI, ⟨hG, hH⟩, hmax⟩, hcard⟩ :=
    Cslib.exists_commonIndep_card_eq_rk_add_rk G.matroid H.matroid S
  refine ⟨I, U, hI, hU, (G.matroid_indep_iff I).mp hG, (H.matroid_indep_iff I).mp hH,
    fun J hJ h₁ h₂ => hmax J hJ ⟨(G.matroid_indep_iff J).mpr h₁,
      (H.matroid_indep_iff J).mpr h₂⟩, ?_⟩
  simpa only [matroid_eRk, ENat.toNat_natCast] using hcard

omit [DecidableEq E] in
theorem weightSplitting [Finite E] : WeightSplitting G.Forest H.Forest := by
  classical
  exact weightSplitting_of_matroids G.matroid H.matroid G.matroid_indep_iff H.matroid_indep_iff

end LGraph

end GraphicMI
