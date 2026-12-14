module

public import GraphicMI.CentroidOrder
public import GraphicMI.Ram.Forest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Subtree counts in a shared array

The array can contain old counts outside the current region. In reverse
discovery order a single addition contracts each child into its parent.
The current active mass is invariant, bounding all intermediate words.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Median

open LGraph TreeCuts

abbrev Pairs (n : ℕ) := List (Fin n × Fin n)
abbrev Counts (n : ℕ) := Fin n → ℕ

variable {E : Type*} {n : ℕ} {G : LGraph (Fin n) E} {T : Finset E}
  {r : Fin n} {U : Finset (Fin n)} {es : Pairs n}

def merge (s : Counts n) (e : Fin n × Fin n) :=
  Function.update s e.1 (s e.1 + s e.2)

def sizes (s : Counts n) (es : Pairs n) := es.foldl merge s

theorem touched (h : Order G T r U es) {e : Fin n × Fin n} (he : e ∈ es) :
    e.1 ∈ U ∧ e.2 ∈ U := by
  induction h with
  | initial => simp at he
  | @attach W l x y _ hx _ _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Finset.mem_insert_of_mem hx,Finset.mem_insert_self _ _⟩
    · exact (ih he).imp (fun t => Finset.mem_insert_of_mem t) (fun t => Finset.mem_insert_of_mem t)

theorem merge_identity (s : Counts n) {x y : Fin n} (hx : x ∈ U) (hy : y ∉ U) :
    (∑ z ∈ U, merge s (x,y) z) = ∑ z ∈ insert y U, s z := by
  rw [Finset.sum_insert hy,add_comm]
  calc
    _ = ∑ z ∈ U, (s z + if x = z then s y else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = x
      · subst z
        simp [merge]
      · simp [merge,Function.update_of_ne hz,Ne.symm hz]
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hx]

theorem bound (h : Order G T r U es) (s : Counts n) (hs : ∀ x, s x ≤ n)
    (hm : (∑ z ∈ U, s z) ≤ n) : ∀ x, sizes s es x ≤ n := by
  induction h generalizing s with
  | initial => exact hs
  | @attach W l x y _ hx hy _ ih =>
    rw [← merge_identity s hx hy] at hm
    refine ih (merge s (x,y)) (fun z => ?_) hm
    by_cases hz : z = x
    · subst z
      exact (Finset.single_le_sum (f := merge s (x,y)) (fun _ _ => Nat.zero_le _) hx).trans hm
    · simpa [merge,Function.update_of_ne hz] using hs z

theorem region_bound (h : Order G T r U es) (s : Counts n) (hs : ∀ x, s x ≤ n)
    (hu : ∀ x ∈ U, s x = 1) : ∀ x, sizes s es x ≤ n := by
  apply bound h s hs
  rw [Finset.sum_congr rfl hu]
  simpa using U.card_le_univ

theorem inc (s : Counts n) (es : Pairs n) (x : Fin n) : s x ≤ sizes s es x := by
  induction es generalizing s with
  | nil => exact le_rfl
  | cons e es ih =>
    refine le_trans ?_ (ih (merge s e))
    by_cases hx : x = e.1
    · subst x
      simp [merge]
    · simp [merge,Function.update_of_ne hx]

theorem left_part (s : Counts n) (es : Pairs n) (i : ℕ) (x : Fin n) :
    sizes s (es.take i) x ≤ sizes s es x := by
  have h := inc (sizes s (es.take i)) (es.drop i) x
  unfold sizes at *
  rwa [← List.foldl_append,List.take_append_drop] at h

theorem size_step (s : Counts n) (es : Pairs n) (i : ℕ) (hi : i < es.length) :
    sizes s (es.take (i+1)) = merge (sizes s (es.take i)) es[i] := by
  rw [List.take_add_one,List.getElem?_eq_getElem hi]
  rw [sizes,List.foldl_append]
  rfl

theorem inert (h : Order G T r U es) (s : Counts n) {x : Fin n} (hx : x ∉ U) :
    sizes s es x = s x := by
  induction h generalizing s with
  | initial => rfl
  | @attach W l a b _ ha _ _ ih =>
    have hn : x ≠ a := fun he => hx (Finset.mem_insert_of_mem (he ▸ ha))
    exact (ih (merge s (a,b)) (fun hm => hx (Finset.mem_insert_of_mem hm))).trans
      (Function.update_of_ne hn _ _)

theorem size_eq (h : Order G T r U es) (s : Counts n) (w : Fin n → ℤ)
    (hs : ∀ x ∈ U, (s x : ℤ) = w x) (x : Fin n) (hx : x ∈ U) :
    (sizes s es x : ℤ) = collect es w x := by
  induction h generalizing s w x with
  | initial => exact hs _ hx
  | @attach W l a b ho ha hb _ ih =>
    change (sizes (merge s (a,b)) l x : ℤ) = collect l (transfer w a b) x
    have hh : ∀ z ∈ insert b W, (merge s (a,b) z : ℤ) = transfer w a b z := by
      intro z hz
      by_cases he : z = a
      · subst z
        simp [merge,transfer,hs _ (Finset.mem_insert_of_mem ha),hs _ (Finset.mem_insert_self _ _)]
      · simp [merge,transfer,Function.update_of_ne he,hs _ hz]
    rcases Finset.mem_insert.mp hx with rfl | hm
    · rw [inert ho _ hb,collect_outside ho _ hb]
      exact hh _ (Finset.mem_insert_self _ _)
    exact ih _ _ (fun _ hm => hh _ (Finset.mem_insert_of_mem hm)) x hm

def parent (es : Pairs n) := es.map fun e => e.1.val
def child (es : Pairs n) := es.map fun e => e.2.val

@[simp] theorem parent_length (es : Pairs n) : (parent es).length = es.length := List.length_map _
@[simp] theorem child_length (es : Pairs n) : (child es).length = es.length := List.length_map _

theorem set_word (s : Counts n) (x : Fin n) (v : ℕ) :
    (List.ofFn s).set x.val v = List.ofFn (Function.update s x v) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_set,List.getElem_ofFn,Function.update_apply,Fin.ext_iff]
  simp [eq_comm]

end GraphicMI.Ram.CentroidRoots.Median
