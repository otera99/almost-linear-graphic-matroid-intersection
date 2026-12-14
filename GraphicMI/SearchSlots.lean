module

public import GraphicMI.BudgetSearch
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

/-!
# The search names every interior budget at most once

The lower and upper certificates at the end are either initial
endpoints or earlier queried reports. Their retrieval only needs the
two currently saved reports. The same statement applies to tree packing.
-/

@[expose] public section

namespace GraphicMI.BudgetSearch

structure Slots (l r n : ℕ) (s : Result) : Prop where
  lower : s.lo = l ∨ s.lo ∈ s.queries
  upper : s.hi = r ∨ s.hi ∈ s.queries
  unique : s.queries.Nodup
  interior : ∀ i ∈ s.queries, l < i ∧ i < r
  length : s.queries.length ≤ n

variable (test : ℕ → Bool)

theorem slots (n l r : ℕ) : Slots l r n (search test n l r) := by
  induction n generalizing l r with
  | zero => exact ⟨.inl rfl,.inl rfl,.nil,by simp [search],Nat.zero_le _⟩
  | succ n ih =>
    rw [search]
    split
    next h =>
      let k := (l+r)/2
      have hl : l < k := by unfold k; omega
      have hr : k < r := by unfold k; omega
      dsimp only
      split
      · obtain ⟨lo,hi,hu,hs,hc⟩ := ih l k
        have hn : k ∉ (search test n l k).queries := fun hm => (hs k hm).2.false
        refine ⟨?_,.inr (List.mem_cons.mpr hi),List.nodup_cons.mpr ⟨hn,hu⟩,?_,Nat.succ_le_succ hc⟩
        · exact lo.imp_right (fun hm => List.mem_cons_of_mem _ hm)
        · intro i hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨hl,hr⟩
          · exact ⟨(hs i hm).1, (hs i hm).2.trans hr⟩
      · obtain ⟨lo,hi,hu,hs,hc⟩ := ih k r
        have hn : k ∉ (search test n k r).queries := fun hm => (hs k hm).1.false
        refine ⟨.inr (List.mem_cons.mpr lo),?_,List.nodup_cons.mpr ⟨hn,hu⟩,?_,Nat.succ_le_succ hc⟩
        · exact hi.imp_right (fun hm => List.mem_cons_of_mem _ hm)
        · intro i hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨hl,hr⟩
          · exact ⟨hl.trans (hs i hm).1, (hs i hm).2⟩
    next => exact ⟨.inl rfl,.inl rfl,.nil,by simp,Nat.zero_le _⟩

/-- The actual endpoint lookups used by the informed arboricity search.
The only possible extra positive slot is m. -/
theorem arbor_slots (m : ℕ) :
    let r := run test m
    r.queries.Nodup ∧
    (∀ i ∈ r.hi :: (r.hi-1) :: r.queries, i = 0 ∨ i = m ∨ i ∈ r.queries) ∧
    ((r.hi :: (r.hi-1) :: r.queries).toFinset.erase 0).card ≤ Nat.clog 2 m + 1 := by
  let r := run test m
  have hs : Slots 0 m (Nat.clog 2 m) r := slots test _ _ _
  have hl : r.hi - 1 = r.lo := by
    by_cases hm : 0 < m
    · have ha := run_spec test (L := fun _ => True) (R := fun _ => True)
        trivial trivial hm (fun _ _ _ => by simp)
      rw [show r.hi = r.lo + 1 from ha.adjacent,Nat.add_sub_cancel]
    · simp [r,run,Nat.eq_zero_of_not_pos hm,search]
  have hc (i) (hi : i ∈ r.hi :: (r.hi-1) :: r.queries) :
      i = 0 ∨ i = m ∨ i ∈ r.queries := by
    rw [hl] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr hs.upper
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hs.lower.imp_right .inr
    · exact .inr (.inr hi)
  refine ⟨hs.unique,hc,?_⟩
  have hsub : (r.hi :: (r.hi-1) :: r.queries).toFinset.erase 0 ⊆ insert m r.queries.toFinset := by
    intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_insert.mpr (((hc i (List.mem_toFinset.mp hi')).resolve_left hne).imp_right
      (fun h => List.mem_toFinset.mpr h))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((List.toFinset_card_le _).trans hs.length) _))

end GraphicMI.BudgetSearch
