module

public import GraphicMI.Ram.SplitCheckData

/-! Generate Kruskal records and the candidate's shifted signed total. -/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM WordRAM.Sep WordRAM.Std

variable {n m M : ℕ} (H : LGraph (Fin n) (Fin m))
  (S : Finset (Fin m)) (x : Fin m → ℕ) (B : ℕ)

theorem key_le (hx : ∀ i, x i ≤ M) (i : Fin m) : key S x i ≤ cap m M :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (hx i)) (by split <;> decide)

theorem cap_le (hB : B ≤ M) : cap m B ≤ cap m M :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _

theorem total_bound (hB : B ≤ M) (hx : ∀ i, x i ≤ M) (j : ℕ) :
    total S x B j ≤ m * cap m M := by
  refine (Finset.sum_le_sum (g := fun _ => cap m M) ?_).trans ?_
  · intro i _
    unfold charge
    split
    · exact key_le S x hx i
    · exact cap_le B hB
  · simp only [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((earlier (m := m) j).card_le_univ.trans_eq (by simp))

theorem key_eq (i : ℕ) (hi : i < m) :
    key S x ⟨i,hi⟩ =
      (m+1)*(List.ofFn x)[i]'(by simpa using hi) +
        (1-(Restrict.bitmap S)[i]'(by simpa using hi)) := by
  by_cases he : (⟨i,hi⟩ : Fin m) ∈ S <;> simp [key,Restrict.bitmap,he]

theorem total_step (i : ℕ) (hi : i < m) :
    let b := (Restrict.bitmap S)[i]'(by simpa using hi)
    total S x B (i+1) = total S x B i + b * key S x ⟨i,hi⟩ + (1-b)*cap m B := by
  unfold total
  rw [earlier_succ ⟨i,hi⟩,Finset.sum_insert (by simp),Nat.add_comm]
  by_cases he : (⟨i,hi⟩ : Fin m) ∈ S <;> simp [charge,Restrict.bitmap,he]

theorem record_get (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < 4) :
    (records H (key S x)).flatten[i*4+j]'(by rw [flat_length]; omega) =
      (row H (key S x) ⟨i,hi⟩)[j]'(by simpa [row]) := by
  rw [(records_uniform H _).getElem_flatten (by simpa using hi) hj]
  simp [records]

theorem record_step (xs : List ℕ) (hx : xs.length = m*4) (i : ℕ) (hi : i < m) :
    let ps := (records H (key S x)).flatten
    (((((ps.take (i*4) ++ xs.drop (i*4)).set (i*4) (key S x ⟨i,hi⟩)).set
      (i*4+1) i).set (i*4+2) ((srcCells H)[i]'(by simpa using hi))).set
      (i*4+3) ((dstCells H)[i]'(by simpa using hi))) =
      ps.take ((i+1)*4) ++ xs.drop ((i+1)*4) := by
  let ps := (records H (key S x)).flatten
  have hp : ps.length = m*4 := flat_length H _
  have h₀ : ps[i*4]'(by omega) = key S x ⟨i,hi⟩ := record_get H S x i hi 0 (by decide)
  have h₁ : ps[i*4+1]'(by omega) = i := record_get H S x i hi 1 (by decide)
  have h₂ : ps[i*4+2]'(by omega) = (srcCells H)[i]'(by simpa using hi) := by
    simpa [ps,row,srcCells] using record_get H S x i hi 2 (by decide)
  have h₃ : ps[i*4+3]'(by omega) = (dstCells H)[i]'(by simpa using hi) := by
    simpa [ps,row,dstCells] using record_get H S x i hi 3 (by decide)
  dsimp only
  have he := hp.trans hx.symm
  rw [set_take_append_drop _ he.le h₀, set_take_append_drop _ he.le h₁,
    set_take_append_drop _ he.le h₂, set_take_append_drop _ he.le h₃, Nat.succ_mul]

wram_def makeRows (m,lim,src,dst,price,mask,rows) {
  acc := 0
  for i in 0 .. m {
    b := mem[mask+i]
    u := (m+1)*mem[price+i]+(1-b)
    mem[rows+i*4] := u
    mem[rows+(i*4+1)] := i
    mem[rows+(i*4+2)] := mem[src+i]
    mem[rows+(i*4+3)] := mem[dst+i]
    acc := acc + b*u + (1-b)*lim
  }
  return acc
}

def rowsSpec : Spec (List ℕ) where
  pre xs args := ⨆ (src : ℕ) (dst : ℕ) (price : ℕ) (mask : ℕ) (rows : ℕ),
    ⌜args = [m,cap m B,src,dst,price,mask,rows] ∧ xs.length = m*4⌝ *
    Assn.list src (srcCells H) * Assn.list dst (dstCells H) *
    Assn.list price (List.ofFn x) * Assn.list mask (Restrict.bitmap S) *
    Assn.list rows xs
  post _ args r := ⨆ (src : ℕ) (dst : ℕ) (price : ℕ) (mask : ℕ) (rows : ℕ),
    ⌜args = [m,cap m B,src,dst,price,mask,rows] ∧ r = total S x B m⌝ *
    Assn.list mask (Restrict.bitmap S) * Assn.list rows (records H (key S x)).flatten

set_option maxHeartbeats 1200000 in
theorem rows_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2^w)
    (hs : (m+1) * cap m M < 2^w) (hB : B ≤ M) (hx : ∀ i, x i ≤ M)
    (hp : p.procs[f]? = some makeRows) :
    Meets w p f ((rowsSpec H S x B).withCost fun _ _ => 105*m + 30) := by
  have hsrc := src_length H
  have hdst := dst_length H
  have hmask := Restrict.bitmap_length S
  have hprice : (List.ofFn x).length = m := List.length_ofFn
  have hflat := flat_length H (key S x)
  have hm : cap m M < 2^w := (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hs
  have hm' : m+1 < 2^w := (Nat.le_mul_of_pos_right _ (by unfold cap; omega)).trans_lt hs
  have hsum : m * cap m M < 2^w :=
    (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans_lt hs
  have h0 : total S x B 0 = 0 := by simp [total]
  sep_enter xs
  sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[m,cap m B,src,dst,price,mask,rows,total S x B i,i,t.1,t.2], i ≤ m,
      85 * (m-i) + 5,
      [Assn.list src (srcCells H),Assn.list dst (dstCells H),Assn.list price (List.ofFn x),
        Assn.list mask (Restrict.bitmap S),Assn.list rows
          ((records H (key S x)).flatten.take (i*4) ++ xs.drop (i*4))]⟩) with ⟨b,u⟩
  · have hlt := (key_le S x hx ⟨i,hhi⟩).trans_lt hm
    have hlt' := (total_bound S x B hB hx (i+1)).trans_lt hsum
    have ht := total_step S x B i hhi
    have hrow := record_step H S x xs h i hhi
    rw [key_eq S x i hhi] at hlt ht hrow
    sep_run
  · sep_run
    exact take_append_drop_eq hflat.le h.le

end GraphicMI.Ram.SplitCheck
