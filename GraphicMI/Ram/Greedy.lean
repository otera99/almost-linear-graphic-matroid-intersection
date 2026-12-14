module

public import GraphicMI.Spanning

/-!
# Edge-order greedy spanning forests

The labels are the positions in the endpoint arrays. Tests include
parallel edges, loops and edges in disconnected components.
-/

@[expose] public section

namespace GraphicMI.Ram

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m))

def earlier (i : ℕ) : Finset (Fin m) := Finset.univ.filter fun e => e.val < i

@[simp] theorem earlier_mem {i : ℕ} {e : Fin m} : e ∈ earlier i ↔ e.val < i := by
  simp [earlier]

@[simp] theorem earlier_zero : earlier (m := m) 0 = ∅ := by ext; simp

@[simp] theorem earlier_all : earlier (m := m) m = Finset.univ := by
  ext e
  simp [e.isLt]

theorem earlier_succ (e : Fin m) : earlier (e.val + 1) = insert e (earlier e.val) := by
  ext i
  rw [earlier_mem, Finset.mem_insert, earlier_mem, ← Fin.val_inj]
  omega

noncomputable def selected (i : ℕ) : Finset (Fin m) := by
  classical
  exact (earlier i).filter fun e => ¬ G.Spans (earlier e.val) e

@[simp] theorem selected_mem (i : ℕ) (e : Fin m) :
    e ∈ selected G i ↔ e.val < i ∧ ¬ G.Spans (earlier e.val) e := by
  classical
  simp [selected]

theorem selected_sub (i : ℕ) : selected G i ⊆ earlier i :=
  fun _ h => earlier_mem.mpr ((selected_mem _ _ _).mp h).1

@[simp] theorem selected_zero : selected G 0 = ∅ := by ext; simp

theorem selected_skip (e : Fin m) (he : G.Spans (earlier e.val) e) :
    selected G (e.val + 1) = selected G e.val := by
  ext i
  by_cases h : i = e
  · subst i
    simp [he]
  · simp only [selected_mem]
    have := Fin.val_ne_of_ne h
    rw [show i.val < e.val + 1 ↔ i.val < e.val from by omega]

theorem selected_take (e : Fin m) (he : ¬ G.Spans (earlier e.val) e) :
    selected G (e.val + 1) = insert e (selected G e.val) := by
  ext i
  by_cases h : i = e
  · subst i
    simp [he]
  · simp only [selected_mem, Finset.mem_insert, h, false_or]
    have := Fin.val_ne_of_ne h
    rw [show i.val < e.val + 1 ↔ i.val < e.val from by omega]

theorem selected_card (i : ℕ) : (selected G i).card ≤ i := by
  refine Finset.card_le_card_of_injOn (t := Finset.range i) Fin.val
    (fun e he => Finset.mem_range.mpr ((selected_mem G i e).mp he).1) Fin.val_injective.injOn
    |>.trans_eq (Finset.card_range _)

theorem selected_succ_card (e : Fin m) (he : ¬ G.Spans (earlier e.val) e) :
    (selected G (e.val + 1)).card = (selected G e.val).card + 1 := by
  rw [selected_take G e he, Finset.card_insert_of_notMem (by simp)]

theorem selected_spec (i : ℕ) (hi : i ≤ m) :
    G.Forest (selected G i) ∧ ∀ e ∈ earlier i, G.Spans (selected G i) e := by
  induction i with
  | zero => simp [LGraph.Forest]
  | succ i ih =>
    obtain ⟨hf, hs⟩ := ih (by omega)
    let e : Fin m := ⟨i, hi⟩
    change G.Forest (selected G (e.val + 1)) ∧
      ∀ j ∈ earlier (e.val + 1), G.Spans (selected G (e.val + 1)) j
    rw [earlier_succ e]
    by_cases he : G.Spans (earlier e.val) e
    · rw [selected_skip G e he]
      refine ⟨hf, ?_⟩
      intro j hj c hc
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he c (fun k hk => hs k hk c hc)
      · exact hs j hj c hc
    · rw [selected_take G e he]
      have hn : ¬ G.Spans (selected G e.val) e :=
        fun h => he fun c hc => h c fun k hk => hc k (selected_sub G e.val hk)
      refine ⟨hf.insert_of_not_spans hn, ?_⟩
      intro j hj c hc
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hc _ (Finset.mem_insert_self _ _)
      · exact hs _ hj c fun k hk => hc k (Finset.mem_insert_of_mem hk)

theorem selected_spanning : G.SpanningForest (selected G m) :=
  ⟨(selected_spec G m le_rfl).1, fun e =>
    (selected_spec G m le_rfl).2 e (by simp)⟩

theorem selected_forest_iff : (selected G m).card = m ↔ G.Forest Finset.univ := by
  rw [← LGraph.rank_eq_of_spanningForest (selected_spanning G)]
  constructor
  · intro h
    have he : selected G m = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [← LGraph.rank_eq_of_spanningForest (selected_spanning G), h]
                                 simp)
    exact he ▸ (selected_spanning G).1
  · intro h
    simp [G.rank_forest h]

def srcCells : List ℕ := List.ofFn fun e => (G.src e).val
def dstCells : List ℕ := List.ofFn fun e => (G.dst e).val

noncomputable def flags : List ℕ :=
  List.ofFn fun e : Fin m => if e ∈ selected G m then 1 else 0

@[simp] theorem src_length : (srcCells G).length = m := List.length_ofFn
@[simp] theorem dst_length : (dstCells G).length = m := List.length_ofFn
@[simp] theorem flags_length : (flags G).length = m := List.length_ofFn

theorem flags_at (i : ℕ) (hi : i < m) :
    (flags G)[i]'(by simpa using hi) = 1 ↔ (⟨i, hi⟩ : Fin m) ∈ selected G m := by
  simp [flags]

end GraphicMI.Ram
