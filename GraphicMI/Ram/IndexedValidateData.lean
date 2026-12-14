module

public import GraphicMI.Ram.IndexedWitness

/-!
# The raw assignment format

A header contains the label count and the budget. Two equally long
columns follow, holding forest numbers and membership flags. Zero
denotes a missing number. Every other number is in 1 through k.
-/

@[expose] public section

namespace GraphicMI.Ram.Indexed.Validate

def record (k u v : ℕ) := u ≤ k ∧ v = if u = 0 then 0 else 1

def good (k : ℕ) (xs ys : List ℕ) (i : ℕ) :=
  ∀ j < i, record k (xs.getD j 0) (ys.getD j 0)

def checked (m k : ℕ) (payload : List ℕ) :=
  payload.length = m+m ∧ good k (payload.take m) (payload.drop m) m

def accepted : List ℕ → Prop
  | m :: k :: payload => checked m k payload
  | _ => False

open Classical in
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem bit_eq (p : Prop) : bit p = 1 ↔ p := by
  unfold bit
  split <;> simp_all

theorem bit_true {p : Prop} (h : p) : bit p = 1 := (bit_eq _).mpr h
theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

variable {m k : ℕ} {xs ys : List ℕ} {i : ℕ}

@[simp] theorem good_zero : good k xs ys 0 := by simp [good]

theorem good_succ (h : good k xs ys i) (hx : i < xs.length) (hy : i < ys.length)
    (hu : xs[i] ≤ k) (hv : ys[i] = if xs[i] = 0 then 0 else 1) :
    good k xs ys (i+1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
  · exact h _ hj
  · rw [List.getD_eq_getElem xs 0 hx,List.getD_eq_getElem ys 0 hy]
    exact ⟨hu,hv⟩

theorem good_at (h : good k xs ys xs.length) (hx : i < xs.length) (hy : i < ys.length) :
    xs[i] ≤ k ∧ ys[i] = if xs[i] = 0 then 0 else 1 := by
  have hi := h i hx
  rw [List.getD_eq_getElem xs 0 hx,List.getD_eq_getElem ys 0 hy] at hi
  exact hi

theorem record_iff (u v : ℕ) :
    record k u v ↔ ∃ x : Option (Fin k),
      u = (x.elim 0 Fin.succ : Fin (k+1)).val ∧ v = if x.isSome then 1 else 0 := by
  constructor
  · rintro ⟨hu,rfl⟩
    cases u with
    | zero => exact ⟨none,by simp⟩
    | succ u => exact ⟨some ⟨u,hu⟩,by simp⟩
  · rintro ⟨_ | x,rfl,rfl⟩ <;> simp [record]

def data (a : Fin m → Option (Fin k)) := colors (number a) ++ Restrict.bitmap (marked a)

@[simp] theorem data_length (a : Fin m → Option (Fin k)) : (data a).length = m+m := by
  simp [data]

theorem data_take (a : Fin m → Option (Fin k)) :
    (data a).take m = colors (number a) :=
  (congrArg (fun i => (data a).take i) (colors_length (number a)).symm).trans List.take_left

theorem data_injective : Function.Injective (data (m := m) (k := k)) := by
  intro a b h
  have he := congrArg (List.take m) h
  rw [data_take,data_take] at he
  funext i
  have hi := congrArg (fun l => l.getD i.val 0) he
  simp [colors,number,i.isLt] at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at hi ⊢
  exact Fin.ext hi

theorem checked_iff (payload : List ℕ) :
    checked m k payload ↔ ∃ a : Fin m → Option (Fin k), payload = data a := by
  constructor
  · rintro ⟨hlen,h⟩
    have hx : (payload.take m).length = m := by simp [hlen]
    have hy : (payload.drop m).length = m := by simp [hlen]
    have hi (i : Fin m) := (record_iff _ _).mp (h i i.isLt)
    choose a hu hv using hi
    have h₁ : payload.take m = colors (number a) := by
      refine List.ext_getElem (hx.trans (colors_length (number a)).symm) ?_
      intro j hj _
      rw [← List.getD_eq_getElem _ 0 hj]
      simpa only [colors,number,List.getElem_ofFn] using hu ⟨j,hj.trans_eq hx⟩
    have h₂ : payload.drop m = Restrict.bitmap (marked a) := by
      refine List.ext_getElem (hy.trans (Restrict.bitmap_length (marked a)).symm) ?_
      intro j hj _
      rw [← List.getD_eq_getElem _ 0 hj]
      simpa only [Restrict.bitmap,List.getElem_ofFn,marked, Finset.mem_filter,
        Finset.mem_univ, true_and] using hv ⟨j,hj.trans_eq hy⟩
    exact ⟨a,by rw [data,← h₁,← h₂,List.take_append_drop]⟩
  · rintro ⟨a,rfl⟩
    refine ⟨data_length _, ?_⟩
    have hy : (data a).drop m = Restrict.bitmap (marked a) :=
      (congrArg (fun i => (data a).drop i) (colors_length (number a)).symm).trans List.drop_left
    rw [data_take,hy]
    intro j hj
    apply (record_iff _ _).mpr
    refine ⟨a ⟨j,hj⟩,?_⟩
    simp [colors,number,marked,Restrict.bitmap,hj]

theorem accepted_iff (raw : List ℕ) : accepted raw ↔
    ∃ m k : ℕ, ∃ a : Fin m → Option (Fin k), raw = m :: k :: data a := by
  match raw with
  | [] | [_] => simp [accepted]
  | m :: k :: payload =>
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (checked_iff payload).mp h
      exact ⟨m,k,a,by rw [ha]⟩
    · rintro ⟨_,_,a,he⟩
      cases he
      exact (checked_iff _).mpr ⟨a,rfl⟩

end GraphicMI.Ram.Indexed.Validate
