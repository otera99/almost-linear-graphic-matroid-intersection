module

public import GraphicMI.Ram.SplitCheckRows

/-! One side of the verifier. Its only shared input is the support bitmap. -/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM WordRAM.Sep WordRAM.Std

open Classical in
noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0

@[simp] theorem bit_eq {P : Prop} : bit P = 1 ↔ P := by simp [bit]
theorem bit_yes {P : Prop} (h : P) : bit P = 1 := bit_eq.mpr h
theorem bit_no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
theorem bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> decide

wram_def side (makeP sortP colP scanP scoreP : ℕ) (n,m,lim,src,dst,price,mask,rows) {
  s := makeP(m,lim,src,dst,price,mask,rows)
  a := rows+m*4
  z := sortP(rows,a+m+m+m+2*n,m,4,0)
  z := colP(rows,m,a+m,a+m+m)
  k := scanP(a+m+m+m,n,m,a+m,a+m+m,a)
  v := scoreP(rows,a,m,lim)
  if v+s == m*lim { return 1 } else { return 0 }
}

def extra (n m : ℕ) := m*4 + space n m
def cost (n m : ℕ) := kruskalCost n m + 145*m + 250

variable {n m M : ℕ} (H : LGraph (Fin n) (Fin m))
  (S : Finset (Fin m)) (x : Fin m → ℕ) (B : ℕ)

theorem split_space (rows : ℕ) :
    let a := rows + m*4
    Assn.list rows (List.replicate (extra n m) 0) =
    Assn.list rows (List.replicate (m*4) 0) *
      Assn.list a (List.replicate m 0) *
      Assn.list (a+m) (List.replicate m 0) *
      Assn.list (a+m+m) (List.replicate m 0) *
      Assn.list (a+m+m+m) (List.replicate (2*n) 0) *
      Assn.list (a+m+m+m+2*n) (List.replicate (m*4) 0) := by
  simp only [extra,space,List.replicate_add,Assn.list_append,
    List.length_replicate,add_assoc,mul_assoc]

noncomputable def sideSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (price : ℕ) (mask : ℕ) (rows : ℕ),
    ⌜args = [n,m,cap m B,src,dst,price,mask,rows] ∧ rows + extra n m < 2^w⌝ *
    Assn.list src (srcCells H) * Assn.list dst (dstCells H) *
    Assn.list price (List.ofFn x) * Assn.list mask (Restrict.bitmap S) *
    Assn.list rows (List.replicate (extra n m) 0)
  post _ args r := ⨆ (src : ℕ) (dst : ℕ) (price : ℕ) (mask : ℕ) (rows : ℕ),
    ⌜args = [n,m,cap m B,src,dst,price,mask,rows] ∧
      r = bit (matchesScore H S x B)⌝ * Assn.list mask (Restrict.bitmap S)

def limit (m M : ℕ) := (m+1)*cap m M + (m+1)*cap m M

theorem calc_fits {w : ℕ} (hs : limit m M < 2^w) (hB : B ≤ M) (hx : ∀ i, x i ≤ M) :
    subtotal H (key S x) (cap m B) m + total S x B m < 2^w := by
  have ht := (subtotal_bound H (key S x) (cap m B) m).trans
    (Nat.mul_le_mul_left _ (cap_le B hB))
  have hl := total_bound S x B hB hx m
  have hm := Nat.mul_le_mul_right (cap m M) (Nat.le_succ m)
  exact (Nat.add_le_add (ht.trans hm) (hl.trans hm)).trans_lt hs

set_option maxHeartbeats 1400000 in
theorem side_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2^w)
    (hs : limit m M < 2^w) (hB : B ≤ M) (hx : ∀ i, x i ≤ M)
    (hp : p.procs[f]? = some (side 10 1 2 3 11))
    (hplaced : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → p.procs[i]? = kruskal.procs[i]?)
    (hrows : p.procs[10]? = some makeRows) (hscore : p.procs[11]? = some score) :
    Meets w p f ((sideSpec H S x B w).withCost fun _ _ => cost n m) := by
  have hcap : (m+1)*cap m M < 2^w := by unfold limit at hs; omega
  have hbound : m*cap m B < 2^w :=
    (Nat.mul_le_mul (Nat.le_succ m) (cap_le B hB)).trans_lt hcap
  have htotal := calc_fits H S x B hs hB hx
  have hmake := rows_meets H S x B hw hcap hB hx hrows
  have hsort := GraphicMI.Ram.sort_meets (p := p) (f := 1) (mg := 4) (cp := 5) (cs := 6)
    (w := w) (hplaced 1 (by decide) (by decide)) (hplaced 4 (by decide) (by decide))
    (hplaced 5 (by decide) (by decide)) (hplaced 6 (by decide) (by decide))
  have hcol := columns_meets H (key S x) (p := p) (f := 2) hw
    (hplaced 2 (by decide) (by decide))
  have hscan := scan_meets (reordered H (key S x)) (p := p) (f := 3)
    (initP := 7) (findP := 8) (unionP := 9) (w := w) (by omega)
    (hplaced 3 (by decide) (by decide)) (hplaced 7 (by decide) (by decide))
    (hplaced 8 (by decide) (by decide)) (hplaced 9 (by decide) (by decide))
  have hsum := score_meets H (key S x) (cap m B) hw hbound hscore
  have hU := records_uniform H (key S x)
  have hL := records_length H (key S x)
  sep_enter aux
  sep_apply split_space (n := n) (m := m) rows
  unfold extra space at h
  sep_step
  sep_step
  sep_step from (records H (key S x), _, 4, 0)
  iterate 2 sep_step
  sep_step from ()
  subst v
  sep_step
  · have hr := bit_yes (show matchesScore H S x B from hcond)
    sep_run
    rw [cost,kruskalCost,hL]
    omega
  · have hr := bit_no (show ¬ matchesScore H S x B from hcond)
    sep_run
    rw [cost,kruskalCost,hL]
    omega

end GraphicMI.Ram.SplitCheck
