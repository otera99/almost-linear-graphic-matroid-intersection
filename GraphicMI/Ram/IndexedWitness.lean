module

public import GraphicMI.Ram.IndexedPacking

/-!
# Optional assignment witnesses, including zero budgets

Use zero as the index of unselected labels, separate from the positive
indices of the k copies. The supplied bitmap marks exactly the nonzero
positions. This represents even an empty packing with no colors available.
-/

@[expose] public section

namespace GraphicMI.Ram.Indexed
open WordRAM

variable {n m k : ℕ} (G : LGraph (Fin n) (Fin m)) (a : Fin m → Option (Fin k))

def number : Fin m → Fin (k+1) := fun e => (a e).elim 0 Fin.succ
def marked := Finset.univ.filter fun e => (a e).isSome
def classSet (i : Fin k) := Finset.univ.filter fun e => a e = some i

theorem filter_zero : (marked a).filter (fun e => number a e = 0) = ∅ := by
  ext e
  rw [Finset.mem_filter, marked, Finset.mem_filter]
  unfold number
  cases a e <;> simp

theorem filter_succ (i : Fin k) :
    (marked a).filter (fun e => number a e = i.succ) = classSet a i := by
  ext e
  rw [Finset.mem_filter, marked, Finset.mem_filter, classSet, Finset.mem_filter]
  unfold number
  cases a e <;> simp

variable {V E : Type*} {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}

theorem witness_iff (h : Presents H G v f) :
    selectedCount G (number a) (marked a) = (marked a).card ↔
      ∀ i, H.Forest ((classSet a i).map f) := by
  rw [selectedCount_iff, map_iff h]
  constructor
  · intro hs i
    rw [← filter_succ]
    exact hs i.succ
  · intro hs i
    cases i using Fin.cases with
    | zero => simp [filter_zero, LGraph.Forest]
    | succ i => rw [filter_succ]; exact hs i

theorem witness_packing [DecidableEq E] (h : Presents H G v f)
    (he : selectedCount G (number a) (marked a) = (marked a).card) :
    H.Packing k ((marked a).map f) := by
  refine ⟨_, (witness_iff G a h).mp he, ?_, ?_⟩
  · intro i j hij
    apply (Finset.disjoint_map f).mpr
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact hij (Option.some.inj
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_map, classSet, marked,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,e,he,rfl⟩
      exact ⟨e,by simp [he],rfl⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp he
      exact ⟨i,e,hi,rfl⟩

theorem packing_iff_witness [DecidableEq E] (h : Presents H G v f) (S : Finset (Fin m)) :
    H.Packing k (S.map f) ↔ ∃ b : Fin m → Option (Fin k), marked b = S ∧
      selectedCount G (number b) (marked b) = (marked b).card := by
  constructor
  · intro hP
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : S = ∅ := by simpa using LGraph.packing_zero_iff.mp hP
      exact ⟨fun _ => none, by simp [h0,marked],
        (witness_iff G _ h).mpr (fun i => Fin.elim0 i)⟩
    · obtain ⟨c,hc⟩ := (packing_map_iff_check G S h hk).mp hP
      have hi := (map_iff h c S).mp ((selectedCount_iff _ _ _).mp hc)
      let b := fun e => if e ∈ S then some (c e) else none
      refine ⟨b, ?_, (witness_iff G b h).mpr ?_⟩
      · ext e
        by_cases he : e ∈ S <;> simp [b,marked,he]
      · intro i
        have he : classSet b i = S.filter fun e => c e = i := by
          ext e
          by_cases he : e ∈ S <;> simp [b,classSet,he]
        rw [he]
        exact hi i
  · rintro ⟨b,rfl,hb⟩
    exact witness_packing G b h hb

theorem witness_correct [DecidableEq E] (h : Presents H G v f)
    {d : ℕ} (hn : n ≤ 2*m) (hk : k ≤ (m+2)^d) (ω : ℕ → Bool) :
    let xs := input G (number a) (marked a)
    wordSize 2 xs ≤ 2 * ((d+3) * (Nat.log 2 (m+2)+1) + 1) ∧
    ∃ r t, RunsTo (wordSize 2 xs) prog xs ω [r,(marked a).card] t ∧
      t ≤ 8500 * (m+1) * (Nat.log 2 (m+2)+1) ∧
      (r = (marked a).card ↔ ∀ i, H.Forest ((classSet a i).map f)) ∧
      (r = (marked a).card → H.Packing k ((marked a).map f)) := by
  obtain ⟨t,hr,ht⟩ := runs G (number a) (marked a) ω
  have hc (i : Fin m) : (number a i).val ≤ (m+2)^d :=
    (Nat.le_of_lt_succ (number a i).isLt).trans hk
  exact ⟨bits _ _ _ hn hc, _, t, hr, ht.trans (cost_le (vertices_le _ _)
    ((marked a).card_le_univ.trans_eq (by simp))), witness_iff G a h, witness_packing G a h⟩

end GraphicMI.Ram.Indexed
