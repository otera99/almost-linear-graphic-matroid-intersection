module

public import GraphicMI.Ram.Labelled
public import WordRAM.Std.SortRec
public import Mathlib.Data.List.FinRange

/-! Sorting edge records by an unsigned key gives a permutation of
the labelled graph, including distinct labels with equal endpoints. -/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Std

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ)

def row (i : Fin m) : List ℕ := [key i, i.val, (H.src i).val, (H.dst i).val]

def records := (List.finRange m).map (row H key)

@[simp] theorem records_length : (records H key).length = m := by simp [records]

theorem records_uniform : Uniform 4 (records H key) := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rfl

@[simp] theorem flat_length : (records H key).flatten.length = m * 4 := by
  rw [(records_uniform H key).length_flatten, records_length]

def order := (List.finRange m).mergeSort (fun i j => decide (key i ≤ key j))

@[simp] theorem order_length : (order key).length = m := by simp [order]

def permute : Fin m ↪ Fin m where
  toFun i := (order key)[i.val]'(by simp)
  inj' := by
    intro i j hij
    have hp : (order key).Perm (List.finRange m) := List.mergeSort_perm _ _
    exact Fin.ext ((hp.nodup_iff.mpr (List.nodup_finRange _)).getElem_inj_iff.mp hij)

theorem permute_mono : Monotone (key ∘ permute key) := by
  have hs : (order key).Pairwise (fun i j => key i ≤ key j) := by
    simpa [order] using List.pairwise_mergeSort
      (le := fun i j => decide (key i ≤ key j))
      (by simp; exact fun _ _ _ => le_trans)
      (by simp; exact fun i j => le_total _ _) (List.finRange m)
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hs i.val j.val (by simp) (by simp) hlt

def reordered : LGraph (Fin n) (Fin m) :=
  ⟨H.src ∘ permute key, H.dst ∘ permute key⟩

theorem presents_reordered {V E : Type*} {G : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}
    (h : Presents G H v f) : Presents G (reordered H key) v ((permute key).trans f) :=
  ⟨fun i => h.src (permute key i), fun i => h.dst (permute key i)⟩

def sortedRows := (records H key).mergeSort (keyLe 0)

theorem rows_eq : sortedRows H key = (order key).map (row H key) :=
  (List.map_mergeSort (l := List.finRange m) (r := fun i j => decide (key i ≤ key j))
    (s := keyLe 0) (f := row H key) (fun _ _ _ _ => rfl)).symm

@[simp] theorem rows_length : (sortedRows H key).length = m := by simp [rows_eq]

theorem rows_uniform : Uniform 4 (sortedRows H key) :=
  (records_uniform H key).perm (List.mergeSort_perm _ _)

@[simp] theorem rows_flat : (sortedRows H key).flatten.length = m * 4 := by
  rw [(rows_uniform H key).length_flatten, rows_length]

theorem row_at (i : Fin m) :
    (sortedRows H key)[i.val]'(by simp) = row H key (permute key i) := by
  simp [rows_eq, permute]

theorem get_field (i : Fin m) (j : ℕ) (hj : j < 4) :
    (sortedRows H key).flatten[i.val * 4 + j]'(by rw [rows_flat]; omega) =
      (row H key (permute key i))[j]'(by simpa [row]) := by
  rw [(rows_uniform H key).getElem_flatten (by simp) hj]
  simp only [row_at H key i]

theorem sorted_src (i : ℕ) (hi : i < m) :
    (sortedRows H key).flatten[i * 4 + 2]'(by rw [rows_flat]; omega) =
    (srcCells (reordered H key))[i]'(by simpa using hi) := by
  rw [get_field H key ⟨i, hi⟩ 2 (by decide)]
  simp [row, srcCells, reordered]

theorem sorted_dst (i : ℕ) (hi : i < m) :
    (sortedRows H key).flatten[i * 4 + 3]'(by rw [rows_flat]; omega) =
    (dstCells (reordered H key))[i]'(by simpa using hi) := by
  rw [get_field H key ⟨i, hi⟩ 3 (by decide)]
  simp [row, dstCells, reordered]

end GraphicMI.Ram
