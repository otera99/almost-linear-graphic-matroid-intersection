module

public import GraphicMI.Ram.RankSort
import Mathlib.Data.List.Basic

/-! Order statistics for a sorted array of labels. The first position
in a tie block counts strictly better labels. The rank is the number
of eligible labels minus this position, saturated at zero. -/

@[expose] public section

namespace GraphicMI.Ram.Rank

structure Total (q : Queries) : Prop where
  trans : ∀ i j k, q.cmp i j → q.cmp j k → q.cmp i k
  total : ∀ i j, q.cmp i j || q.cmp j i

variable (q : Queries) (m : ℕ)

def eligible := ((List.range m).filter q.ok).length

def rank (x : ℕ) :=
  eligible q m - (m - ((List.range m).filter (q.cmp x)).length)

def order := (List.range m).mergeSort q.cmp

def previous (i : ℕ) := if i = 0 then 0 else (order q m).getD (i-1) 0

def current (i : ℕ) := if i = 0 then eligible q m else rank q m (previous q m i)

@[simp] theorem order_length : (order q m).length = m := by simp [order]

theorem perm : (order q m).Perm (List.range m) := List.mergeSort_perm _ _

theorem eligible_le : eligible q m ≤ m :=
  (List.length_filter_le _ _).trans_eq List.length_range

@[simp] theorem eligible_zero : eligible q 0 = 0 := rfl

theorem eligible_succ : eligible q (m + 1) = eligible q m + (q.ok m).toNat := by
  simp only [eligible, List.range_succ, List.filter_append, List.length_append]
  cases h : q.ok m <;> simp [h]

@[simp] theorem previous_zero : previous q m 0 = 0 := rfl
@[simp] theorem current_zero : current q m 0 = eligible q m := rfl

theorem index_lt (i : ℕ) (hi : i < m) : (order q m)[i]'(by simpa using hi) < m :=
  List.mem_range.mp ((perm q m).mem_iff.mp (List.getElem_mem _))

theorem previous_succ (i : ℕ) (hi : i < m) :
    previous q m (i+1) = (order q m)[i]'(by simpa using hi) := by
  simp only [previous, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact List.getD_eq_getElem _ _ _

theorem current_succ (i : ℕ) (hi : i < m) :
    current q m (i+1) = rank q m ((order q m)[i]'(by simpa using hi)) := by
  simp [current, previous_succ q m i hi]

variable {q m} (hq : Total q)
include hq

theorem Total.ordered {i j : ℕ} (hi : i < (order q m).length)
    (hj : j < (order q m).length) (hij : i ≤ j) :
    q.cmp (order q m)[i] (order q m)[j] := by
  rcases hij.eq_or_lt with rfl | hlt
  · simpa using hq.total (order q m)[i] (order q m)[i]
  · exact List.pairwise_iff_getElem.mp
      (List.pairwise_mergeSort hq.trans hq.total (List.range m)) i j hi hj hlt

theorem Total.same {x y : ℕ} (hxy : q.cmp x y) (hyx : q.cmp y x) :
    rank q m x = rank q m y := by
  have he : q.cmp x = q.cmp y := by
    funext z
    exact Bool.eq_iff_iff.mpr ⟨hq.trans y x z hyx, hq.trans x y z hxy⟩
  simp only [rank, he]

private theorem Total.first {i : ℕ} (hi : i < (order q m).length)
    (hlt : ∀ j, (hj : j < (order q m).length) → j < i →
      ¬ q.cmp (order q m)[i] (order q m)[j]) :
    rank q m (order q m)[i] = eligible q m - i := by
  let xs := order q m
  let le := q.cmp xs[i]
  have ha : ((xs.take i).filter le) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_take]
    exact hlt j _ (by rw [List.length_take] at hj; omega)
  have hb : ((xs.drop i).filter le) = xs.drop i := by
    apply List.filter_eq_self.mpr
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [List.getElem_drop]
    exact hq.ordered hi _ (Nat.le_add_right _ _)
  have hc : ((List.range m).filter le).length = m - i := by
    rw [← ((perm q m).filter le).length_eq]
    change (xs.filter le).length = _
    rw [← List.take_append_drop i xs, List.filter_append, ha, hb, List.nil_append,
      List.length_drop, order_length]
  rw [show rank q m xs[i] = eligible q m - (m - ((List.range m).filter le).length) from rfl,
    hc, Nat.sub_sub_self (hi.le.trans_eq (order_length q m))]

theorem Total.keep {i : ℕ} (hi : i < m)
    (hc : q.cmp ((order q m)[i]'(by simpa using hi)) (previous q m i)) :
    current q m (i+1) = current q m i := by
  rw [current_succ q m i hi]
  cases i with
  | zero => exact hq.first _ (by intros; omega)
  | succ i =>
    rw [previous_succ q m i (by omega)] at hc
    rw [current_succ q m i (by omega)]
    exact hq.same hc (hq.ordered _ _ (Nat.le_succ _))

theorem Total.change {i : ℕ} (hi : i < m)
    (hc : ¬ q.cmp ((order q m)[i]'(by simpa using hi)) (previous q m i)) :
    current q m (i+1) = eligible q m - i := by
  rw [current_succ q m i hi]
  apply hq.first
  intro j hj hji h
  cases i with
  | zero => omega
  | succ i =>
    rw [previous_succ q m i (by omega)] at hc
    exact hc (hq.trans _ _ _ h (hq.ordered hj _ (Nat.le_of_lt_succ hji)))

end GraphicMI.Ram.Rank
