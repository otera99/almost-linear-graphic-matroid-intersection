module

public import GraphicMI.Ram.Labelled
public import GraphicMI.PreprocessBasic
import Mathlib.Data.List.Sort

/-! Filtering an ordered list of labels by its characteristic vector. -/

@[expose] public section

namespace GraphicMI.Ram.Restrict

variable {m n : ℕ} (S : Finset (Fin m))

def bitmap : List ℕ := List.ofFn fun i : Fin m => if i ∈ S then 1 else 0
def kept (i : ℕ) := ((List.finRange m).take i).filter fun j => decide (j ∈ S)
def size (i : ℕ) := (kept S i).length

@[simp] theorem bitmap_length : (bitmap S).length = m := List.length_ofFn
@[simp] theorem kept_zero : kept S 0 = [] := by simp [kept]
@[simp] theorem size_zero : size S 0 = 0 := by simp [size]

theorem size_le (i : ℕ) : size S i ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

theorem bit (i : ℕ) (hi : i < m) :
    (bitmap S)[i]'(by simpa using hi) = 1 ↔ (⟨i,hi⟩ : Fin m) ∈ S := by
  simp [bitmap]

theorem kept_succ (i : ℕ) (hi : i < m) :
    kept S (i+1) = if (⟨i,hi⟩ : Fin m) ∈ S then kept S i ++ [⟨i,hi⟩] else kept S i := by
  unfold kept
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi), List.filter_append]
  split <;> simp_all

theorem kept_full : kept S m = (List.finRange m).filter (fun j => decide (j ∈ S)) := by
  simp [kept, List.take_of_length_le]

theorem mem_kept (j : Fin m) : j ∈ kept S m ↔ j ∈ S := by
  simp [kept_full]

theorem nodup : (kept S m).Nodup := by
  rw [kept_full]
  exact (List.nodup_finRange _).filter _

@[simp] theorem size_full : size S m = S.card := by
  have he : (kept S m).toFinset = S := by ext; simp [mem_kept]
  exact (List.toFinset_card_of_nodup (nodup S)).symm.trans (congrArg Finset.card he)

def index : Fin S.card ↪ Fin m where
  toFun i := (kept S m)[i.val]'(i.isLt.trans_eq (size_full S).symm)
  inj' := by
    intro i j he
    exact Fin.ext ((nodup S).getElem_inj_iff.mp he)

theorem index_mono : StrictMono (index S) := by
  have h : (kept S m).Pairwise (· < ·) := by
    rw [kept_full]
    exact (List.sortedLT_finRange m).pairwise.filter _
  intro i j hij
  exact List.pairwise_iff_getElem.mp h i j _ _ hij

theorem index_image : Finset.univ.map (index S) = S := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact (mem_kept S _).mp (List.getElem_mem _)

def buf (g : Fin m → ℕ) (xs : List ℕ) (i : ℕ) :=
  (kept S i).map g ++ xs.drop (size S i)

@[simp] theorem buf_zero (g : Fin m → ℕ) (xs : List ℕ) : buf S g xs 0 = xs := by
  simp [buf]

theorem buf_length (g : Fin m → ℕ) (xs : List ℕ) (hx : xs.length = m)
    (i : ℕ) (hi : i ≤ m) : (buf S g xs i).length = m := by
  rw [buf, List.length_append, List.length_map, List.length_drop, hx]
  exact Nat.add_sub_of_le ((size_le S i).trans hi)

theorem buf_write (g : Fin m → ℕ) (xs : List ℕ) (hx : xs.length = m)
    (i : ℕ) (hi : i < m) (he : (⟨i,hi⟩ : Fin m) ∈ S) :
    (buf S g xs i).set (size S i) (g ⟨i,hi⟩) = buf S g xs (i+1) := by
  have hlt : size S i < xs.length := (size_le S i).trans_lt (hi.trans_eq hx.symm)
  have hsz : size S (i+1) = size S i + 1 := by
    simp [size, kept_succ S i hi, he]
  unfold buf
  rw [List.set_append_right _ _ (by simp [size]), List.length_map,
    show size S i - (kept S i).length = 0 from Nat.sub_self _,
    List.drop_eq_getElem_cons hlt, List.set_cons_zero, hsz, kept_succ S i hi, ite_eq_left he,
    List.map_append, List.append_assoc]
  rfl

theorem buf_full (g : Fin m → ℕ) (xs : List ℕ) :
    buf S g xs m = (List.ofFn fun i => g (index S i)) ++ xs.drop S.card := by
  have he : (kept S m).map g = List.ofFn fun i => g (index S i) := by
    refine List.ext_getElem (by rw [List.length_map, List.length_ofFn]; exact size_full S)
      fun i _ _ => ?_
    simp [index]
    rfl
  rw [buf, he, size_full]

end GraphicMI.Ram.Restrict
