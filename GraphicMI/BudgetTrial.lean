module

public import GraphicMI.BudgetOracle

/-!
# Algorithm 4 and Corollary 28 with actual packing attempts

Search aborts when a requested tape rejects. The output contains the
actual forests of the packing attempt at the final budget. The dense
witness here uses a tight set from finite matroid union. Extracting the
witness from a saved split circulation is proved independently in
`GraphicMI.SplitCertificate`.
-/

@[expose] public section

namespace GraphicMI.LGraph

set_option synthInstance.maxSize 1024

variable {V E : Type*} (G : LGraph V E)

/-- Forest partition and a lower-bound witness. -/
structure ArborOutput where
  budget : ℕ
  packed : G.Packed budget
  witness : Finset V

/-- A list of pairwise edge-disjoint spanning trees. -/
structure TreeOutput where
  budget : ℕ
  packed : G.Packed budget

variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {N b : ℕ}

def ArborOutput.Valid (out : G.ArborOutput) : Prop :=
  out.packed.labels = Finset.univ ∧
  (∀ j, G.Packing j Finset.univ → out.budget ≤ j) ∧
  (0 < Fintype.card E → G.Dense (out.budget - 1) out.witness)

def TreeOutput.Valid (out : G.TreeOutput) : Prop :=
  (∀ i, G.SpanningTree (out.packed.blocks.assign i)) ∧
  ∀ j, G.TreePacking j → j ≤ out.budget

/-- Obtain a tight test set by the matroid union theorem. -/
noncomputable def rankWitness (k : ℕ) : Finset E :=
  (G.packing_minmax k Finset.univ).choose_spec.choose

open Classical in
/-- Search components of this test set for the dense witness.
Only the edgeless instance may use the fallback on the final budget. -/
noncomputable def denseWitness (k : ℕ) : Finset V :=
  if h : ∃ U ∈ G.parts (G.rankWitness k), G.Dense k U then h.choose else ∅

theorem denseWitness_valid (hg : G.Loopless) {k : ℕ} (hno : ¬G.Packing k Finset.univ) :
    G.Dense k (G.denseWitness k) := by
  let I := (G.packing_minmax k Finset.univ).choose
  have hs : I ⊆ Finset.univ ∧ G.rankWitness k ⊆ Finset.univ ∧ G.Packing k I ∧
      (∀ F ⊆ Finset.univ, G.Packing k F → F.card ≤ I.card) ∧
      I.card = (Finset.univ \ G.rankWitness k).card + k * G.rank (G.rankWitness k) :=
    (G.packing_minmax k Finset.univ).choose_spec.choose_spec
  obtain ⟨_, _, hp, _, hc⟩ := hs
  have hh : I.card < Fintype.card E := by
    apply lt_of_le_of_ne I.card_le_univ
    exact fun he => hno ((Finset.eq_univ_of_card _ he) ▸ hp)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hc
  have hw := G.dense_of_deficiency hg hc.ge hh
  rw [denseWitness, dite_eq_left hw]
  exact hw.choose_spec.2

variable (hn : 2 * Fintype.card E ≤ N) (hN : 2 ≤ N)

open Classical in
noncomputable def arborAttempt (τ : G.SearchTape N b) : Option G.ArborOutput :=
  let result := arborRun (G.answers hn τ)
  if G.Accessed hn τ result.queries then
    (G.budgetQuery hn τ result.hi).map (fun B =>
      ⟨result.hi, B, G.denseWitness (result.hi - 1)⟩)
  else none

open Classical in
noncomputable def treeAttempt (τ : G.SearchTape N b) : Option G.TreeOutput :=
  let result := treeRun (Fintype.card V) (G.answers hn τ)
  if G.Accessed hn τ result.queries then
    (G.budgetQuery hn τ result.lo).map (fun B => ⟨result.lo, B⟩)
  else none

include hN in
theorem arbor_observed (hg : G.Loopless) (τ : G.SearchTape N b)
    (ha : G.Accessed hn τ (arborRun (G.answers hn τ)).queries) :
    let r := arborRun (G.answers hn τ)
    G.ArboricityCertificate r.hi ∧
      (∀ j, G.Packing j Finset.univ → r.hi ≤ j) ∧
      r.queries.length ≤ Nat.clog 2 (Fintype.card E) := by
  obtain ⟨p, hp, he⟩ := G.ideal_answers hn hN τ
  have hr : arborRun (G.answers hn τ) = arborRun p := by
    apply BudgetSearch.search_congr
    intro j hj
    rw [coverTest, coverTest, he j (ha j hj)]
  rw [hr]
  obtain ⟨h, hm, hc, _⟩ := G.arboricity_of_oracle hg p (fun j _ _ => hp j)
  exact ⟨h, hm, hc⟩

include hN in
theorem tree_observed (hv : 2 ≤ Fintype.card V) (τ : G.SearchTape N b)
    (ha : G.Accessed hn τ (treeRun (Fintype.card V) (G.answers hn τ)).queries) :
    let r := treeRun (Fintype.card V) (G.answers hn τ)
    G.TreePacking r.lo ∧ (∀ j, G.TreePacking j → j ≤ r.lo) ∧
      r.queries.length ≤ Nat.clog 2 (Fintype.card E + 1) := by
  obtain ⟨p, hp, he⟩ := G.ideal_answers hn hN τ
  have hr : treeRun (Fintype.card V) (G.answers hn τ) = treeRun (Fintype.card V) p := by
    apply BudgetSearch.search_congr
    intro j hj
    rw [treeTest, treeTest, he j (ha j hj)]
  rw [hr]
  obtain ⟨h, hm, hc, _⟩ := G.treePacking_of_oracle hv p (fun j _ _ => hp j)
  exact ⟨h, hm, hc⟩

include hN in
theorem arbor_exact (hg : G.Loopless) (τ : G.SearchTape N b) {out : G.ArborOutput}
    (he : G.arborAttempt hn τ = some out) : ArborOutput.Valid G out := by
  unfold arborAttempt at he
  dsimp only at he
  split at he
  next ha =>
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hc, hmin, _⟩ := G.arbor_observed hn hN hg τ ha
    have hmax := G.query_max hn hN τ hB
    refine ⟨?_, hmin, ?_⟩
    · apply Finset.eq_univ_of_card
      exact le_antisymm B.labels.card_le_univ
        (by simpa only [Finset.card_univ] using hmax.2 _ hc.partition)
    · intro hm
      obtain ⟨U, hu⟩ := hc.witness hm
      exact G.denseWitness_valid hg hu.obstruction
  next => contradiction

include hN in
theorem tree_exact (hv : 2 ≤ Fintype.card V) (τ : G.SearchTape N b) {out : G.TreeOutput}
    (he : G.treeAttempt hn τ = some out) : TreeOutput.Valid G out := by
  unfold treeAttempt at he
  dsimp only at he
  split at he
  next ha =>
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨ht, hmax, _⟩ := G.tree_observed hn hN hv τ ha
    have heq := (G.query_max hn hN τ hB).trees_iff.mp ht
    refine ⟨trees_of_saturation B.blocks.independent B.blocks.separate ?_, hmax⟩
    have h : Finset.univ.biUnion B.blocks.assign = B.labels := by
      ext e
      simp [B.blocks.covers]
    rw [h]
    exact heq
  next => contradiction

include hN in
/-- Theorem 2 with the actual Algorithm 3 oracle, including empty input. -/
theorem arbor_guarantee (hg : G.Loopless) (hb : 0 < b) :
    Restart.Guarantee (G.arborAttempt hn (b := b)) (ArborOutput.Valid G) (N ^ b) := by
  refine G.search_guarantee hn hN hb (fun τ _ => G.arbor_exact hn hN hg τ) ?_
  intro τ ht
  let r := arborRun (G.answers hn τ)
  have ha : G.Accessed hn τ r.queries := by
    intro j hj
    have h := (BudgetSearch.query_bound (coverTest (G.answers hn τ)) (Fintype.card E) j hj).2
    exact ht j (by omega)
  have hs := G.arbor_observed hn hN hg τ ha
  have hbound : r.hi ≤ Fintype.card E := hs.2.1 _ (G.packing_singletons hg)
  unfold arborAttempt
  dsimp only
  rw [ite_eq_left ha, ne_eq, Option.map_eq_none_iff]
  exact ht r.hi (by omega)

include hN in
/-- Corollary 28 with the actual Algorithm 3 oracle. -/
theorem tree_guarantee (hv : 2 ≤ Fintype.card V) (hb : 0 < b) :
    Restart.Guarantee (G.treeAttempt hn (b := b)) (TreeOutput.Valid G) (N ^ b) := by
  refine G.search_guarantee hn hN hb (fun τ _ => G.tree_exact hn hN hv τ) ?_
  intro τ ht
  let r := treeRun (Fintype.card V) (G.answers hn τ)
  have hd := Nat.div_le_self (Fintype.card E) (Fintype.card V - 1)
  have ha : G.Accessed hn τ r.queries := by
    intro j hj
    have h := (BudgetSearch.query_bound (treeTest (Fintype.card V) (G.answers hn τ))
      (Fintype.card E / (Fintype.card V - 1) + 1) j hj).2
    exact ht j (by omega)
  have hs := G.tree_observed hn hN hv τ ha
  have hbound : r.lo ≤ Fintype.card E := (hs.1.bound hv).trans hd
  unfold treeAttempt
  dsimp only
  rw [ite_eq_left ha, ne_eq, Option.map_eq_none_iff]
  exact ht r.lo (by omega)

end GraphicMI.LGraph
