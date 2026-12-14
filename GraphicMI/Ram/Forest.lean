module

public import GraphicMI.Ram.Scan
public import GraphicMI.Ram.Entry

/-!
# A deterministic Word RAM spanning forest program

The input contains n, m and two arrays of m vertex indices.
The output replaces n by the rank and appends one bit per label.
The two header words coincide precisely for an independent edge set.
The program uses m extra cells for these bits, then 2n for union-find.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Sep WordRAM.Std

wram_def forestMain (scanP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  k := scanP(len + m, n, m, 2, 2 + m, len)
  mem[0] := k
  return len + m
}

def forestProg : Program := ⟨[forestMain 1, scan 2 3 4, ufInit, ufFind, ufUnion 3]⟩

theorem forestProg_det : forestProg.IsDeterministic := by
  intro s hs
  simp only [forestProg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m))

def encode : List ℕ := [n, m] ++ srcCells G ++ dstCells G

noncomputable def output : List ℕ :=
  [(selected G m).card, m] ++ srcCells G ++ dstCells G ++ flags G

@[simp] theorem encode_length : (encode G).length = 2 + m + m := by
  simp [encode]
  omega

@[simp] theorem output_length : (output G).length = (encode G).length + m := by
  simp [output]
  omega

theorem input_heap :
    Assn.list 0 (encode G ++ List.replicate (m + 2*n) 0) =
    Assn.list 0 [n, m] * Assn.list 2 (srcCells G) * Assn.list (2 + m) (dstCells G) *
      Assn.list (encode G).length (List.replicate m 0) *
      Assn.list ((encode G).length + m) (List.replicate (2*n) 0) := by
  rw [Assn.list_append, zero_add, List.replicate_add, Assn.list_append, List.length_replicate]
  unfold encode
  simp only [Assn.list_append, List.length_append, src_length, List.length_cons,
    List.length_nil, zero_add, mul_assoc]

theorem output_heap :
    Assn.list 0 (output G) =
    Assn.list 0 [(selected G m).card, m] * Assn.list 2 (srcCells G) *
      Assn.list (2 + m) (dstCells G) * Assn.list (encode G).length (flags G) := by
  unfold output
  simp only [Assn.list_append, List.length_append, src_length, dst_length, List.length_cons,
    List.length_nil, zero_add, encode_length]

set_option maxHeartbeats 800000 in
theorem forestMain_meets {w : ℕ} (hs : (encode G).length + (m + 2*n) < 2^w) :
    Meets w forestProg 0 (inputSpec (encode G) (m + 2*n) (output G) (scanCost n m + 60)) := by
  have hp : forestProg.procs[0]? = some (forestMain 1) := rfl
  have hlen := encode_length G
  have hout := output_length G
  have hscan := scan_meets G (p := forestProg) (f := 1) (initP := 2) (findP := 3) (unionP := 4)
    (w := w) (by omega) rfl rfl rfl rfl
  sep_enter
  sep_apply input_heap G
  iterate 2 sep_step
  subst m_1 n_1
  iterate 2 sep_step
  subst k
  sep_apply (output_heap G).symm
  sep_run

theorem forest_fits {c : ℕ} (hc : 2 ≤ c) :
    (encode G).length + (m + 2*n) < 2 ^ wordSize c (encode G) := by
  have hn : n ≤ (encode G).foldr max 0 := by
    simp [encode]
  have hlen := encode_length G
  refine lt_of_le_of_lt ?_ (pow_lt_two_pow_wordSize (by omega) _)
  apply le_trans _ (Nat.pow_le_pow_right (by omega) hc)
  nlinarith

theorem forestProg_runsTo {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize c (encode G)) forestProg (encode G) ω (output G) t ∧
      t ≤ scanCost n m + 62 := by
  have hs := forest_fits G hc
  exact runsTo_inputSpec (forestMain_meets G hs) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) (by simp) ω

/-- Read the last m words from a valid output as a characteristic vector. -/
def decode (m : ℕ) (out : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (out.drop (2 + m + m))[i.val]? = some 1

theorem decode_output : decode m (output G) = selected G m := by
  have h : (output G).drop (2 + m + m) = flags G := by
    let prefixCells := [(selected G m).card, m] ++ srcCells G ++ dstCells G
    have hlen : prefixCells.length = 2 + m + m := by simp [prefixCells]; omega
    rw [← hlen]
    exact List.drop_left
  ext i
  simp only [decode, h, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getElem?_eq_getElem (show i.val < (flags G).length by simp), Option.some.injEq]
  exact flags_at G i.val i.isLt

theorem output_header :
    (output G)[0]? = some (selected G m).card ∧ (output G)[1]? = some m :=
  ⟨rfl, rfl⟩

/-- End-to-end correctness, including loops, parallel labels, and empty inputs. -/
theorem forestProg_correct {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ out t, RunsTo (wordSize c (encode G)) forestProg (encode G) ω out t ∧
      t ≤ 25*n + 122 + m * (60 * Nat.log 2 n + 198) ∧
      G.SpanningForest (decode m out) ∧
      out[0]? = some (G.rank Finset.univ) ∧ out[1]? = some m ∧
      (out[0]? = out[1]? ↔ G.Forest Finset.univ) := by
  obtain ⟨t, hrun, hcost⟩ := forestProg_runsTo G hc ω
  refine ⟨output G, t, hrun, hcost.trans ?_, ?_⟩
  · simp only [scanCost, ufFindCost]
    exact le_of_eq (by ring)
  · simp only [decode_output, (output_header G).1, (output_header G).2,
      LGraph.rank_eq_of_spanningForest (selected_spanning G), Option.some.injEq]
    exact ⟨selected_spanning G, trivial, trivial, selected_forest_iff G⟩

end GraphicMI.Ram
