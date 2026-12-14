module

public import GraphicMI.Ram.Restrict

/-!
# Rank and independence of a bitmap in a single RAM run

The scan works on the packed columns in scratch space and reuses
the old source column for its temporary output. Only two words are
returned, the rank and the number of chosen labels.
-/

@[expose] public section

namespace GraphicMI.Ram.Restrict
open WordRAM WordRAM.Sep WordRAM.Std

wram_def test (packP scanP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  k := packP(m,2,2+m,2+m+m,len,len+m)
  r := scanP(len+m+m,n,k,len,len+m,2)
  mem[0] := r
  mem[1] := k
  return 2
}

def testProg : Program := ⟨[test 1 2,pack,scan 3 4 5,ufInit,ufFind,ufUnion 4]⟩

theorem testProg_det : testProg.IsDeterministic := by
  intro s hs
  simp only [testProg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))

theorem split_test :
    let len := (input G S).length
    Assn.list 0 (input G S ++ List.replicate (m+m+2*n) 0) =
      Assn.list 0 [n,m] * Assn.list 2 (srcCells G) * Assn.list (2+m) (dstCells G) *
      Assn.list (2+m+m) (bitmap S) * Assn.list len (List.replicate m 0) *
      Assn.list (len+m) (List.replicate m 0) * Assn.list (len+m+m) (List.replicate (2*n) 0) := by
  dsimp only
  rw [List.replicate_add, ← List.append_assoc, Assn.list_append, zero_add,
    List.length_append, List.length_replicate, ← Nat.add_assoc, split_input]

set_option maxHeartbeats 1200000 in
theorem test_meets {w : ℕ} (hs : (input G S).length + (m+m+2*n) < 2^w) :
    Meets w testProg 0 (inputSpec (input G S) (m+m+2*n)
      [(selected (G.restrict (index S)) S.card).card,S.card]
      (scanCost n S.card + 70*m + 140)) := by
  have hp : testProg.procs[0]? = some (test 1 2) := rfl
  have hlen := input_length G S
  have hk : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have hsrc := src_length (G.restrict (index S))
  have hdst := dst_length (G.restrict (index S))
  have h₁ : ((srcCells G).take S.card).length = S.card := by simp [hk]
  have hpck := pack_meets G S (p := testProg) (w := w) (f := 1) (by omega) rfl
  have hscan := scan_meets (G.restrict (index S)) (p := testProg) (w := w)
    (f := 2) (initP := 3) (findP := 4) (unionP := 5) (by omega) rfl rfl rfl rfl
  sep_enter
  sep_apply split_test G S
  iterate 2 sep_step
  subst n_1 m_1
  sep_step
  subst k
  sep_apply Assn.list_append (input G S).length (srcCells (G.restrict (index S)))
    ((List.replicate m 0).drop S.card)
  sep_apply Assn.list_append ((input G S).length+m) (dstCells (G.restrict (index S)))
    ((List.replicate m 0).drop S.card)
  sep_apply list_split 2 (xs := srcCells G) (h := S.card) (hk.trans_eq (src_length G).symm)
  sep_run

theorem test_runs {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize c (input G S)) testProg (input G S) ω
      [(selected (G.restrict (index S)) S.card).card,S.card] t ∧
      t ≤ scanCost n S.card + 70*m + 142 := by
  have hs : (input G S).length + (m+m+2*n) < 2 ^ wordSize c (input G S) := by
    have hn : n ≤ (input G S).foldr max 0 := by simp [input, encode]
    refine lt_of_le_of_lt ?_ (pow_lt_two_pow_wordSize (by omega) _)
    apply le_trans _ (Nat.pow_le_pow_right (by omega) hc)
    rw [input_length]
    nlinarith
  exact runsTo_inputSpec (test_meets G S hs) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) (by simp) ω

theorem test_correct {V E : Type*} {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}
    (h : Presents H G v f) (hn : n ≤ 2*m) (ω : ℕ → Bool) :
    let xs := input G S
    let F := S.map f
    wordSize 2 xs ≤ 2 * (Nat.log 2 (m+2) + 4) ∧
    ∃ r t, RunsTo (wordSize 2 xs) testProg xs ω [r,S.card] t ∧
      t ≤ 25*n + 202 + 70*m + S.card * (60 * Nat.log 2 n + 198) ∧
      r = H.rank F ∧ (r = S.card ↔ H.Forest F) := by
  obtain ⟨t,hr,ht⟩ := test_runs G S (c := 2) le_rfl ω
  have h' := presents G S h
  refine ⟨bits G S hn, _, t, hr, ht.trans_eq ?_, ?_, ?_⟩
  · simp only [scanCost, ufFindCost]
    ring
  · rw [← labels S f, h'.rank, LGraph.rank_eq_of_spanningForest (selected_spanning _)]
  · rw [← labels S f, ← h'.forest_iff, selected_forest_iff]

end GraphicMI.Ram.Restrict
