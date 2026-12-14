module

public import GraphicMI.Ram.IndexedInput
public import GraphicMI.Ram.IndexedCompact

/-!
# Checking all color classes with one Word RAM program

The input stores the two endpoint columns, a column of indices and
a selection bitmap. After numbering incident pairs, the old endpoint
columns are free for use in packing, and the index column serves as
scratch space for the union-find scan.
-/

@[expose] public section

namespace GraphicMI.Ram.Indexed
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (assignP packP scanP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  b := len+m+m
  s := assignP(n,m,2,2+m,2+m+m,len,b)
  count := packP(m,len,len+m,2+m+m+m,2,2+m)
  l := (m+m)*2
  r := scanP(b+l+l,s,count,2,2+m,2+m+m)
  mem[0] := r
  mem[1] := count
  return 2
}

def prog : Program :=
  ⟨[main 1 9 10,assign 2 3 4 5,pairNames,Compact.tag,msortRec 6 7 4,Compact.scatter,
    mergeRec 8,copy,copySlice,Restrict.pack,scan 11 12 13,ufInit,ufFind,ufUnion 12]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m k : ℕ} (G : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)
  (S : Finset (Fin m))

def cost (m s j : ℕ) :=
  3 * msortCost 71 17 (m+m) + 380*m + 400 + scanCost s j

noncomputable def selectedCount :=
  (selected ((numbered G c).restrict (Restrict.index S)) S.card).card

set_option maxHeartbeats 2000000 in
theorem main_meets {w : ℕ} (hs : (input G c S).length + extra m (vertices G c) < 2^w)
    (hb : ∀ i, (c i).val * n + n < 2^w) :
    Meets w prog 0 (inputSpec (input G c S) (extra m (vertices G c))
      [selectedCount G c S, S.card] (cost m (vertices G c) S.card)) := by
  have hp : prog.procs[0]? = some (main 1 9 10) := rfl
  have hlen := input_length G c S
  have hk : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have h₁ : ((colors c).take S.card).length = S.card := by simp [hk]
  have hsrc := src_length G
  have hdst := dst_length G
  have hvs := vertices_le G c
  unfold extra at hs
  have hnew := assign_meets G c (p := prog) (w := w) (f := 1) (pairP := 2) (tagP := 3)
    (sortP := 4) (scatterP := 5) (mg := 6) (cp := 7) (cs := 8)
    (by omega) hb rfl rfl rfl rfl rfl rfl rfl rfl
  have hpck := Restrict.pack_meets (numbered G c) S (p := prog) (w := w)
    (f := 9) (by omega) rfl
  have hscan := scan_meets ((numbered G c).restrict (Restrict.index S)) (p := prog)
    (w := w) (f := 10) (initP := 11) (findP := 12) (unionP := 13)
    (by omega) rfl rfl rfl rfl
  sep_enter
  sep_apply split_input G c S (vertices G c)
  iterate 3 sep_step
  subst n_1 m_1 b
  sep_step from ()
  sep_step
  subst count
  sep_apply Assn.list_append 2 (srcCells ((numbered G c).restrict (Restrict.index S)))
    ((srcCells G).drop S.card)
  sep_apply Assn.list_append (2+m) (dstCells ((numbered G c).restrict (Restrict.index S)))
    ((dstCells G).drop S.card)
  sep_apply list_split (2+m+m) (xs := colors c) (h := S.card) (hk.trans_eq (colors_length c).symm)
  sep_run
  · subst r
    rfl
  · rw [cost]
    omega

theorem runs (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize 2 (input G c S)) prog (input G c S) ω
      [selectedCount G c S,S.card] t ∧ t ≤ cost m (vertices G c) S.card + 2 := by
  have hs := fits G c S (vertices_le G c)
  exact runsTo_inputSpec (main_meets G c S hs (code_fits G c S)) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) (by simp) ω

end GraphicMI.Ram.Indexed
