module

public import GraphicMI.DenseSet
public import GraphicMI.BudgetSearch

/-!
# Algorithm 4 and Theorem 2 at the packing-oracle level

An arbitrary exact maximum-cardinality packing oracle determines the
budget decisions uniquely. Binary search returns an optimal partition
and a dense-set certificate for one less forest. The proof keeps the
query list explicit, including the cases of zero and one edge.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} [DecidableEq E] {k r : ℕ} {F : Finset E} {G : LGraph V E}

def MaximumPacking (G : LGraph V E) (k : ℕ) (F : Finset E) : Prop :=
  G.Packing k F ∧ ∀ T, G.Packing k T → T.card ≤ F.card

theorem MaximumPacking.card_eq {I : Finset E} (h : G.MaximumPacking k F)
    (h' : G.MaximumPacking k I) : F.card = I.card :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem Packing.mono_budget (h : G.Packing k F) (hk : k ≤ r) : G.Packing r F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact packing_add_iff.mpr ⟨F, ∅, disjoint_bot_right, Finset.union_empty _, h,
    G.packing_empty d⟩

variable [Fintype E] (G)

/-- Finite matroid union supplies an exact oracle for the semantic theorem. -/
theorem exists_maximum_oracle : ∃ oracle : ℕ → Finset E, ∀ j, G.MaximumPacking j (oracle j) := by
  apply Classical.axiomOfChoice
  intro j
  obtain ⟨I, _, _, _, hp, hm, _⟩ := G.packing_minmax j Finset.univ
  exact ⟨I, hp, fun T => hm T (Finset.subset_univ _)⟩

/-- The initial upper endpoint of Algorithm 4 assigns one distinct color per label. -/
theorem packing_singletons (hg : G.Loopless) :
    G.Packing (Fintype.card E) Finset.univ := by
  classical
  apply Packing.of_color (Fintype.equivFin E)
  intro i e he
  refine ⟨fun x => decide (x = G.src e), ?_, ?_⟩
  · simp [Cross, (hg e).symm]
  · intro j hj hne
    exact (hne ((Fintype.equivFin E).injective
      ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp he).2.symm))).elim

def coverTest (oracle : ℕ → Finset E) (j : ℕ) : Bool :=
  decide ((oracle j).card = Fintype.card E)

def arborRun (oracle : ℕ → Finset E) :=
  BudgetSearch.run (coverTest oracle) (Fintype.card E)

/-- The complete query list is invariant under the choice of a particular
maximum packing at every budget. -/
theorem arborRun_eq {p q : ℕ → Finset E} (hp : ∀ j, G.MaximumPacking j (p j))
    (hq : ∀ j, G.MaximumPacking j (q j)) : arborRun p = arborRun q := by
  have ht : coverTest p = coverTest q := by
    funext j
    simp only [coverTest, (hp j).card_eq (hq j)]
  rw [arborRun, arborRun, ht]

variable [DecidableEq V]

structure ArboricityCertificate (a : ℕ) : Prop where
  partition : G.Packing a Finset.univ
  witness : 0 < Fintype.card E → ∃ U, G.Dense (a - 1) U
  empty : Fintype.card E = 0 → a = 0

/-- A verifier need only check the proposed partition and the one dense set. -/
theorem ArboricityCertificate.minimal {G : LGraph V E} {a : ℕ}
    (h : G.ArboricityCertificate a) (hp : G.Packing k Finset.univ) : a ≤ k := by
  by_cases hm : Fintype.card E = 0
  · rw [h.empty hm]
    exact Nat.zero_le _
  obtain ⟨U, hu⟩ := h.witness (Nat.pos_of_ne_zero hm)
  by_contra! hlt
  exact hu.obstruction (hp.mono_budget (by omega))

variable [Fintype V]

/-- The oracle is only assumed correct at nontrivial budgets. -/
theorem arboricity_of_oracle (hg : G.Loopless) (oracle : ℕ → Finset E)
    (h : ∀ j, 0 < j → j < Fintype.card E → G.MaximumPacking j (oracle j)) :
    let result := arborRun oracle
    G.ArboricityCertificate result.hi ∧
    (∀ k, G.Packing k Finset.univ → result.hi ≤ k) ∧
    result.queries.length ≤ Nat.clog 2 (Fintype.card E) ∧
    ∀ j ∈ result.queries, 0 < j ∧ j < Fintype.card E := by
  by_cases hm : 0 < Fintype.card E
  · have hlo : ∃ U, G.Dense 0 U := by
      by_contra hno
      have hp := (G.packing_all_iff hg 0).mpr (fun U hu => hno ⟨U, hu⟩)
      have he := congrArg Finset.card (packing_zero_iff.mp hp)
      simp only [Finset.card_univ, Finset.card_empty] at he
      omega
    have hs := BudgetSearch.run_spec (coverTest oracle) (L := fun k => ∃ U, G.Dense k U)
      (R := fun k => G.Packing k Finset.univ) hlo (G.packing_singletons hg) hm (by
        intro j hj hlt
        obtain ⟨hp, hmax⟩ := h j hj hlt
        simp only [coverTest, decide_eq_true_eq]
        split
        · rename_i he
          rwa [Finset.eq_univ_of_card _ he] at hp
        · rename_i he
          exact G.dense_of_packing hg hp hmax (lt_of_le_of_ne (oracle j).card_le_univ he))
    have hc : G.ArboricityCertificate (arborRun oracle).hi := by
      refine ⟨hs.upper, fun _ => ?_, fun hz => (hm.ne' hz).elim⟩
      unfold arborRun
      rw [hs.adjacent, Nat.add_sub_cancel]
      exact hs.lower
    exact ⟨hc, fun _ => hc.minimal, hs.calls, hs.range⟩
  · have hz := Nat.eq_zero_of_not_pos hm
    have he : (Finset.univ : Finset E) = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_univ, hz])
    have hr : arborRun oracle = ⟨0, 0, []⟩ := by
      simp [arborRun, BudgetSearch.run, hz, BudgetSearch.search]
    dsimp only
    rw [hr]
    exact ⟨⟨by rw [he]; exact G.packing_empty _, fun hpos => (hm hpos).elim, fun _ => rfl⟩,
      fun k _ => Nat.zero_le k, by simp, by simp⟩

/-- Theorem 2, optimal partition with the witness (22). -/
theorem arboricity (hg : G.Loopless) :
    ∃ a, G.ArboricityCertificate a ∧ ∀ j, G.Packing j Finset.univ → a ≤ j := by
  obtain ⟨oracle, h⟩ := G.exists_maximum_oracle
  obtain ⟨hc, hmin, _⟩ := G.arboricity_of_oracle hg oracle (fun j _ _ => h j)
  exact ⟨_, hc, hmin⟩

end GraphicMI.LGraph
