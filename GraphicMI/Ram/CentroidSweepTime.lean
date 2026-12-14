module

public import GraphicMI.Ram.CentroidSweepData

/-! Remaining calls in the descending sweep and their CPU time. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

variable {n : ℕ} (key : Fin n → Fin n) (adj : Fin n → List (Fin n))
  (part : Fin n → Finset (Fin n))

def bill (i : ℕ) :=
  ((((List.finRange n).take (n-i)).filter fun p => decide (key p = p)).map
    (fun p => Region.cost (part p) adj)).sum

theorem bill_zero (h : Classes part key) :
    bill key adj part 0 ≤ 520 * LGraph.TreeCuts.Search.budget adj Finset.univ + 616*n := by
  have hn : (reps key).Nodup := (List.nodup_finRange _).filter _
  unfold bill
  rw [Nat.sub_zero,List.take_of_length_le (by simp)]
  exact (List.sum_toFinset _ hn).symm.trans_le (Region.cost_layer h _)

@[simp] theorem bill_all : bill key adj part n = 0 := by simp [bill]

theorem bill_step {i : ℕ} (hi : i < n) :
    let p : Fin n := ⟨n-1-i,by omega⟩
    bill key adj part i = bill key adj part (i+1) +
      if key p = p then Region.cost (part p) adj else 0 := by
  have h : n-i = n-(i+1)+1 := by omega
  have he : n-(i+1) < (List.finRange n).length := by simp; omega
  rw [bill,bill,h,List.take_add_one,List.getElem?_eq_getElem he,List.filter_append,
      List.map_append,List.sum_append,List.getElem_finRange]
  simp [show n-(i+1) = n-1-i by omega]
  split <;> rename_i hh <;> simp [hh]

end GraphicMI.Ram.CentroidRoots.Sweep
