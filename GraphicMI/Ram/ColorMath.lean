module

public import GraphicMI.Ram.ColorRow

/-! A label receives the unique one-based index of its forest.
Unselected labels retain the initial zero. -/

@[expose] public section

namespace GraphicMI.Ram.ColorPublisher

open WordRAM WordRAM.Sep LGraph Fresh.Driver

variable {m k : ℕ} {V : Type*} {G : LGraph V (Fin m)} {S : Finset (Fin m)}
    (B : G.Blocks k S)

def atRow (i : ℕ) (e : Fin m) :=
  ∑ j ∈ seen k i, if e ∈ B.assign j then j.val+1 else 0

def colors := List.ofFn (atRow B k)

@[simp] theorem colors_length : (colors B).length = m := List.length_ofFn

theorem seen_succ (i : Fin k) : seen k (i.val+1) = insert i (seen k i) := by
  ext j
  simp only [seen,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
  omega

theorem hit {i : ℕ} {j : Fin k} {e : Fin m} (hj : j.val < i) (he : e ∈ B.assign j) :
    atRow B i e = j.val+1 := by
  unfold atRow
  rw [Finset.sum_eq_single_of_mem j (by simp [seen,hj])]
  · simp [he]
  intro a _ hn
  have h := Finset.disjoint_left.mp (B.separate hn)
  exact ite_eq_right (fun ha => h ha he)

theorem atRow_step (j : Fin k) :
    paint (atRow B j) (j.val+1) (B.assign j) = atRow B (j.val+1) := by
  funext e
  by_cases he : e ∈ B.assign j
  · rw [hit B (Nat.lt_succ_self _) he]
    simp [paint,he]
  simp [paint,he,atRow,seen_succ,Finset.sum_insert (show j ∉ seen k j by simp [seen])]

theorem zero (x : ℕ) : Assn.free x m = Assn.list x (List.ofFn (atRow B 0)) := by
  apply congrArg (Assn.list x)
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [atRow,seen]

theorem selected (j : Fin k) (e : Fin m) :
    (colors B)[e.val]'(by simp) = j.val+1 ↔ e ∈ B.assign j := by
  simp only [colors,List.getElem_ofFn,Fin.eta]
  refine ⟨fun h => ?_,hit B j.isLt⟩
  by_cases he : e ∈ S
  · obtain ⟨j',hj'⟩ := (B.covers e).mp he
    rw [hit B j'.isLt hj'] at h
    rwa [show j = j' by exact Fin.ext (by omega)]
  have hx (j : Fin k) : e ∉ B.assign j := fun hj => he ((B.covers _).mpr ⟨j,hj⟩)
  simp [atRow,hx] at h

theorem unused (e : Fin m) :
    (colors B)[e.val]'(by simp) = 0 ↔ e ∉ S := by
  simp only [colors,List.getElem_ofFn,Fin.eta]
  constructor
  · intro h he
    obtain ⟨j,hj⟩ := (B.covers e).mp he
    rw [hit B j.isLt hj] at h
    omega
  intro he
  have hx (j : Fin k) : e ∉ B.assign j := fun hj => he ((B.covers _).mpr ⟨j,hj⟩)
  simp [atRow,hx]

def spent (i : ℕ) := ∑ j ∈ seen k i, (B.assign j).card

@[simp] theorem spent_zero : spent B 0 = 0 := by simp [spent,seen]

theorem spent_step (j : Fin k) :
    spent B (j.val+1) = (B.assign j).card + spent B j := by
  unfold spent
  rw [seen_succ,Finset.sum_insert (by simp [seen])]

theorem spent_le (i : ℕ) : spent B i ≤ m := by
  have h : Set.PairwiseDisjoint (↑(seen k i) : Set (Fin k)) B.assign :=
    fun _ _ _ _ hij => B.separate hij
  unfold spent
  rw [← Finset.card_biUnion h]
  exact Finset.card_le_univ _ |>.trans_eq (by simp)

def pending (x i : ℕ) :=
  Fresh.Driver.records Fin.val (x+2*i) ((List.ofFn B.assign).drop i)

theorem pending_step (x : ℕ) (j : Fin k) : pending B x j =
    record Fin.val (x+2*j.val) (B.assign j) * pending B x (j.val+1) := by
  unfold pending
  rw [List.drop_eq_getElem_cons (by simp),List.getElem_ofFn,Fin.eta,Fresh.Driver.records,
    show x+2*(j.val+1) = x+2*j.val+2 by omega]

theorem pending_end (x : ℕ) : pending B x k = 1 := by
  rw [pending,List.drop_eq_nil_of_le (by simp),Fresh.Driver.records]

end GraphicMI.Ram.ColorPublisher
