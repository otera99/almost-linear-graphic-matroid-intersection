module

public import GraphicMI.Arboricity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Constructive edge-disjoint spanning-tree packing (Corollary 28)

A packing of k forests fills k(n-1) slots exactly when every forest
spans and is connected. The budget search retains the largest feasible
budget and the query list is independent of ties in the packing oracle.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} {G : LGraph V E} {F : Finset E} {k j : ℕ}

def SpanningTree (G : LGraph V E) (F : Finset E) : Prop :=
  G.Forest F ∧ ∀ x y, G.Joined F x y

def TreePacking (G : LGraph V E) (k : ℕ) : Prop :=
  ∃ b : Fin k → Finset E, (∀ i, G.SpanningTree (b i)) ∧
    Pairwise (fun i j => Disjoint (b i) (b j))

theorem TreePacking.mono (h : G.TreePacking k) (hj : j ≤ k) : G.TreePacking j := by
  obtain ⟨b, ht, hd⟩ := h
  exact ⟨b ∘ Fin.castLE hj, fun _ => ht _, fun _ _ hi => hd ((Fin.castLE_injective hj).ne hi)⟩

variable [Fintype V]

theorem Forest.card_le_vertices (hf : G.Forest F) : F.card ≤ Fintype.card V - 1 := by
  simpa only [Finset.card_univ] using G.forest_card_on Finset.univ hf
    (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

theorem spanningTree_iff : G.SpanningTree F ↔ G.Forest F ∧ F.card = Fintype.card V - 1 := by
  classical
  constructor
  · rintro ⟨hf, hc⟩
    have hparts : (G.parts F).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro U hU W hW
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hW
      exact G.part_eq (hc x y)
    have h := G.rank_add_card_parts F
    rw [G.rank_forest hf] at h
    exact ⟨hf, le_antisymm hf.card_le_vertices (by omega)⟩
  · rintro ⟨hf, he⟩
    refine ⟨hf, fun x y => G.mem_part.mp (G.part_mem_iff.mpr ?_)⟩
    have h := G.rank_add_card_parts F
    rw [G.rank_forest hf, he] at h
    have hparts : (G.parts F).card ≤ 1 := by omega
    exact Finset.card_le_one.mp hparts _ (G.mem_parts F y) _ (G.mem_parts F x)

variable [DecidableEq E]

theorem Packing.card_le_slots (hp : G.Packing k F) : F.card ≤ k * (Fintype.card V - 1) := by
  obtain ⟨b, hf, _, rfl⟩ := hp
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul Finset.univ b (Fintype.card V - 1)
      (fun i _ => (hf i).card_le_vertices)

/-- When all slots are filled, the given block decomposition already
consists of spanning trees. -/
theorem trees_of_saturation {b : Fin k → Finset E} (hf : ∀ i, G.Forest (b i))
    (hd : Pairwise (fun i j => Disjoint (b i) (b j)))
    (hc : (Finset.univ.biUnion b).card = k * (Fintype.card V - 1)) :
    ∀ i, G.SpanningTree (b i) := by
  have heq : (∑ i, (b i).card) = ∑ _ : Fin k, (Fintype.card V - 1) := by
    rw [Finset.card_biUnion (fun _ _ _ _ hij => hd hij)] at hc
    simpa using hc
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => (hf i).card_le_vertices)).mp heq
  exact fun i => spanningTree_iff.mpr ⟨hf i, h i (Finset.mem_univ _)⟩

theorem treePacking_iff :
    G.TreePacking k ↔ ∃ F, G.Packing k F ∧ F.card = k * (Fintype.card V - 1) := by
  constructor
  · rintro ⟨b, ht, hd⟩
    refine ⟨Finset.univ.biUnion b, ⟨b, fun i => (ht i).1, hd, rfl⟩, ?_⟩
    rw [Finset.card_biUnion (fun _ _ _ _ hij => hd hij)]
    simp [fun i => (spanningTree_iff.mp (ht i)).2]
  · rintro ⟨_, ⟨b, hf, hd, rfl⟩, hc⟩
    exact ⟨b, trees_of_saturation hf hd hc, hd⟩

theorem MaximumPacking.trees_iff (hp : G.MaximumPacking k F) :
    G.TreePacking k ↔ F.card = k * (Fintype.card V - 1) := by
  rw [treePacking_iff]
  exact ⟨fun ⟨_, h, he⟩ => le_antisymm hp.1.card_le_slots (he ▸ hp.2 _ h),
    fun he => ⟨F, hp.1, he⟩⟩

variable [Fintype E]

theorem TreePacking.bound (h : G.TreePacking k) (hn : 2 ≤ Fintype.card V) :
    k ≤ Fintype.card E / (Fintype.card V - 1) := by
  obtain ⟨F, _, hc⟩ := treePacking_iff.mp h
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (hc ▸ F.card_le_univ)

def treeTest (n : ℕ) (oracle : ℕ → Finset E) (k : ℕ) : Bool :=
  decide ((oracle k).card ≠ k * (n - 1))

def treeRun (n : ℕ) (oracle : ℕ → Finset E) :=
  BudgetSearch.run (treeTest n oracle) (Fintype.card E / (n - 1) + 1)

variable (G)

omit [Fintype V] in
theorem treeRun_eq {p q : ℕ → Finset E} (hp : ∀ j, G.MaximumPacking j (p j))
    (hq : ∀ j, G.MaximumPacking j (q j)) (n : ℕ) : treeRun n p = treeRun n q := by
  have ht : treeTest n p = treeTest n q := by
    funext j
    simp only [treeTest, (hp j).card_eq (hq j)]
  rw [treeRun, treeRun, ht]

theorem treePacking_of_oracle (hn : 2 ≤ Fintype.card V) (oracle : ℕ → Finset E)
    (h : ∀ j, 0 < j → j ≤ Fintype.card E / (Fintype.card V - 1) →
      G.MaximumPacking j (oracle j)) :
    let result := treeRun (Fintype.card V) oracle
    G.TreePacking result.lo ∧
    (∀ j, G.TreePacking j → j ≤ result.lo) ∧
    result.queries.length ≤ Nat.clog 2 (Fintype.card E + 1) ∧
    ∀ j ∈ result.queries, 0 < j ∧ j ≤ Fintype.card E / (Fintype.card V - 1) := by
  let u := Fintype.card E / (Fintype.card V - 1)
  have hlo : G.TreePacking 0 := treePacking_iff.mpr ⟨∅, G.packing_empty _, by simp⟩
  have hhi : ¬ G.TreePacking (u + 1) := fun ht => (Nat.not_succ_le_self u) (ht.bound hn)
  have hs := BudgetSearch.run_spec (treeTest (Fintype.card V) oracle) (L := G.TreePacking)
    (R := fun j => ¬ G.TreePacking j) hlo hhi (Nat.succ_pos _) (by
      intro j hj hj'
      have ht := (h j hj (Nat.le_of_lt_succ hj')).trees_iff
      simp only [treeTest, decide_eq_true_eq, ht]
      split
      · assumption
      · exact not_not.mp (by assumption))
  refine ⟨hs.lower, ?_, hs.calls.trans ?_, ?_⟩
  · intro j hj
    by_contra! hlt
    apply hs.upper
    rw [hs.adjacent]
    exact hj.mono hlt
  · exact Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.div_le_self _ _))
  · intro j hj
    exact ⟨(hs.range j hj).1, Nat.le_of_lt_succ (hs.range j hj).2⟩

theorem maximum_treePacking (hn : 2 ≤ Fintype.card V) :
    ∃ k, G.TreePacking k ∧ ∀ j, G.TreePacking j → j ≤ k := by
  obtain ⟨oracle, h⟩ := G.exists_maximum_oracle
  obtain ⟨hp, hmax, _⟩ := G.treePacking_of_oracle hn oracle (fun j _ _ => h j)
  exact ⟨_, hp, hmax⟩

end GraphicMI.LGraph
