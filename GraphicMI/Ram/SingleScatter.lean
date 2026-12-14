module

public import GraphicMI.Ram.SingleOrder

/-! Filter zero scores and undo the comparison permutation in one pass. -/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank WordRAM WordRAM.Sep WordRAM.Std

variable {n m : ℕ} (q : Queries) (H : LGraph (Fin n) (Fin m))

noncomputable def bitmapAt (i : ℕ) :=
  List.ofFn fun j : Fin m =>
    if j ∈ (earlier i).image (index q m) then
      if j ∈ chosen q H then 1 else 0
    else (H.src j).val

@[simp] theorem bitmap_length (i : ℕ) : (bitmapAt q H i).length = m := List.length_ofFn

@[simp] theorem bitmap_zero : bitmapAt q H 0 = srcCells H := by
  simp [bitmapAt,srcCells]

@[simp] theorem bitmap_full : bitmapAt q H m = Restrict.bitmap (chosen q H) := by
  have he : Finset.univ.image (index q m) = Finset.univ := by
    ext j
    simp [index_surj q j]
  simp [bitmapAt,Restrict.bitmap,he]

@[simp] theorem scores_length (m : ℕ) : (scores q m).length = m := List.length_ofFn

theorem bitmap_set (i : ℕ) (hi : i < m) :
    (bitmapAt q H i).set ((order q m)[i]'(by simp [hi]))
       (if (scores q m)[(order q m)[i]'(by simpa using hi)]'(by simpa using Rank.index_lt q m i hi) = 0
        then 0 else (flags (sorted q H))[i]'(by simp [hi])) = bitmapAt q H (i+1) := by
  let e : Fin m := ⟨i,hi⟩
  have he : (if (scores q m)[(order q m)[i]'(by simpa using hi)]'(by simpa using Rank.index_lt q m i hi) = 0
        then 0 else (flags (sorted q H))[i]'(by simp [hi])) =
      if index q m e ∈ chosen q H then 1 else 0 := by
    simp only [mem_chosen,scores,flags,List.getElem_ofFn]
    change (if rank q m (index q m e).val = 0 then 0 else
      if e ∈ selected (sorted q H) m then 1 else 0) = _
    by_cases hz : rank q m (index q m e).val = 0
    · simp only [hz,ite_true,lt_self_iff_false,and_false,ite_false]
    · simp only [hz,ite_false,Nat.pos_of_ne_zero hz,and_true]
  rw [he,← index_val q e]
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have hlt : j < m := by simpa using hj
  have hearlier : earlier (i+1) = insert e (earlier i) := earlier_succ e
  simp only [List.getElem_set,bitmapAt,List.getElem_ofFn,hearlier,Finset.image_insert,
    Finset.mem_insert]
  by_cases h : (index q m e).val = j
  · subst j
    simp only [Fin.eta,ite_true,true_or]
  · have hne : (⟨j,hlt⟩ : Fin m) ≠ index q m e := fun hh => h (congrArg Fin.val hh.symm)
    simp only [h,hne,ite_false,false_or]

wram_def scatter (m, a, b, flags, out) {
  for i in 0 .. m {
    j := mem[a+i]
    if mem[b+j] == 0 {
      mem[out+j] := 0
    } else {
      mem[out+j] := mem[flags+i]
    }
  }
  return 0
}

noncomputable def scatterSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (b : ℕ) (bits : ℕ) (out : ℕ),
    ⌜args = [m,a,b,bits,out]⌝ * Assn.list a (order q m) * Assn.list b (scores q m) *
      Assn.list bits (flags (sorted q H)) * Assn.list out (srcCells H)
  post _ args r := ⨆ (a : ℕ) (b : ℕ) (bits : ℕ) (out : ℕ),
    ⌜args = [m,a,b,bits,out] ∧ r = 0⌝ * Assn.list out (Restrict.bitmap (chosen q H))

theorem scatter_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some scatter) :
    Meets w p f ((scatterSpec q H).withCost fun _ _ => 55*m+20) := by
  have ha := order_length q m
  have hb := scores_length q m
  have hf := flags_length (sorted q H)
  sep_enter
  sep_for (fun i (j : ℕ) => ⟨[m,a,b,bits,out,i,j], i ≤ m, 42*(m-i)+5,
    [Assn.list a (order q m),Assn.list b (scores q m),Assn.list bits (flags (sorted q H)),
     Assn.list out (bitmapAt q H i)]⟩) with j
  · have hj := Rank.index_lt q m i hhi
    have hlen := bitmap_length q H i
    have he := bitmap_set q H i hhi
    sep_step
    subst j_1
    sep_run
    · rwa [ite_eq_left hcond] at he
    · rwa [ite_eq_right hcond] at he
  · sep_run

end GraphicMI.Ram.Single
