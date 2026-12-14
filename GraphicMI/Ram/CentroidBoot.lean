module

public import GraphicMI.Ram.CentroidStart

/-!
# Computing compact coordinates and initial forest in one execution

Reserve 7m words for the mask, the component IDs and the union-find
records. Sorting uses the region immediately after those words. No
assumption on leftover sorting scratch is needed by the forest scan.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Boot

open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (tagP sortP scatterP scanP dumpP : ℕ) (len) {
  m := mem[1]
  l := m + m
  a := len + m * 7
  z := tagP(2,l,a)
  z := sortP(a,a + l * 2,l,2,0)
  n := scatterP(a,l,2)
  k := scanP(len+m+n,n,m,2,2+m,len)
  z := dumpP(len+m+n,n,len+m)
  mem[0] := k
  return len + m + n
}

def prog : Program :=
  ⟨[main 1 2 3 7 11,Compact.tag,msortRec 4 5 2,Compact.scatter,mergeRec 6,copy,copySlice,
    scan 8 9 10,ufInit,ufFind,ufUnion 9,dump 9]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    wram_no_rand

variable {n m : ℕ} (key : Fin (m+m) → ℕ) (K : LGraph (Fin n) (Fin m))

def scratch (m : ℕ) := m*7 + ((m+m)*2 + (m+m)*2)
def cost (n m : ℕ) := Compact.cost (m+m) + CentroidRoots.cost n m + 90

noncomputable def spec : Spec Unit where
  pre _ args := ⌜args = [(Compact.input key).length]⌝ * $ (cost n m : ℤ) *
    Assn.list 0 (Compact.input key ++ List.replicate (scratch m) 0)
  post _ _ v := ⌜v = (output K).length + n⌝ * emitted K

theorem split_input :
    let len := (Compact.input key).length
    Assn.list 0 (Compact.input key ++ List.replicate (scratch m) 0) =
      Assn.list 0 [0,m] * Assn.list 2 (List.ofFn key) *
      Assn.list len (List.replicate (m*7) 0) *
      Assn.list (len+m*7) (List.replicate ((m+m)*2) 0) *
      Assn.list (len+m*7+(m+m)*2) (List.replicate ((m+m)*2) 0) := by
  dsimp only [scratch]
  rw [Assn.list_append,zero_add,List.replicate_add,Assn.list_append,List.length_replicate,
    List.replicate_add,Assn.list_append,List.length_replicate]
  simp only [Compact.input,Assn.list_append,List.length_cons,List.length_nil,zero_add,mul_assoc]

theorem forest_space (len : ℕ) (hn : n ≤ m+m) :
    Assn.list len (List.replicate (m*7) 0) =
      Assn.list len (List.replicate m 0) * Assn.list (len+m) (List.replicate n 0) *
      Assn.list (len+m+n) (List.replicate (2*n) 0) *
      Assn.list (len+m+n+2*n) (List.replicate (m*7-(m+n+2*n)) 0) := by
  conv => lhs; rw [show m*7 = m + (n + (2*n + (m*7-(m+n+2*n)))) by omega]
  simp only [List.replicate_add,Assn.list_append,List.length_replicate,mul_assoc]

theorem endpoints (he : Compact.compacted key = srcCells K ++ dstCells K) :
    Assn.list 2 (Compact.compacted key) =
    Assn.list 2 (srcCells K) * Assn.list (2+m) (dstCells K) := by
  rw [he,Assn.list_append,src_length]

set_option maxHeartbeats 1800000 in
theorem main_meets {w : ℕ} (hs : (Compact.input key).length + scratch m < 2^w)
    (hw : 7 < 2^w) (hn : (Compact.names key).card = n)
    (he : Compact.compacted key = srcCells K ++ dstCells K) :
    Meets w prog 0 (spec key K) := by
  have hp : prog.procs[0]? = some (main 1 2 3 7 11) := rfl
  have htag := Compact.tag_meets key (p := prog) (f := 1) (w := w) (by omega) rfl
  have hsort := sort_meets (p := prog) (f := 2) (mg := 4) (cp := 5) (cs := 6)
    (w := w) rfl rfl rfl rfl
  have hsct := Compact.scatter_meets key (p := prog) (f := 3) (w := w) (by omega) rfl
  have hscan := scan_meets K (p := prog) (f := 7) (initP := 8) (findP := 9) (unionP := 10)
    (w := w) (by omega) rfl rfl rfl rfl
  have hdump := dump_meets (p := prog) (f := 11) (findP := 9) (w := w) (by omega) rfl rfl
  have hlen := Compact.input_length key
  have hout := output_length K
  have heq : (Compact.input key).length = (encode K).length := by
    rw [hlen,encode_length,Nat.add_assoc]
  have hU := Compact.pairs_uniform key
  have hL := Compact.pairs_length key
  have hc : n ≤ m+m := hn ▸ Compact.card_le key
  unfold scratch at hs
  sep_enter
  sep_apply split_input key
  iterate 3 sep_step
  subst m_1 a
  sep_step
  sep_step from (Compact.pairs key, _, 2, 0)
  sep_step from ()
  subst n_1
  sep_apply endpoints key K he
  sep_apply forest_space (Compact.input key).length hc
  sep_step
  subst k
  sep_apply state_eq K m ((Compact.input key).length+m+n)
  sep_apply Assn.uf_eq ((Compact.input key).length+m+n) n S
  have hu : UFInv n t S d := by assumption
  have hv : Valid K S := ⟨by assumption,hu.rep_lt,hu.rep_rep⟩
  sep_apply Assn.uf_intro hu
  sep_step from (n,S,_)
  sep_step
  sep_apply (output_heap K).symm
  sep_apply (split_output K S).symm
  sep_apply emit K hv
  sep_run
  unfold cost CentroidRoots.cost Compact.cost
  rw [hL]
  omega

end GraphicMI.Ram.CentroidRoots.Boot
