module

public import GraphicMI.Ram.Columns

/-!
# A Word RAM implementation of Kruskal's algorithm

Records are supplied in label order as (key, label, source, destination).
The output supplies the sorted records, plus one selection bit per record.
The first two words are the resulting rank and the number of labels.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Sep WordRAM.Std

wram_def kruskalMain (sortP colP scanP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  z := sortP(2, len + m + m + m + 2 * n, m, 4, 0)
  z := colP(2, m, len + m, len + m + m)
  k := scanP(len + m + m + m, n, m, len + m, len + m + m, len)
  mem[0] := k
  return len + m
}

def kruskal : Program :=
  ⟨[kruskalMain 1 2 3, msortRec 4 5 1, columns, scan 7 8 9,
    mergeRec 6, copy, copySlice, ufInit, ufFind, ufUnion 8]⟩

theorem kruskal_det : kruskal.IsDeterministic := by
  intro s hs
  simp only [kruskal, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ)

def kruskalInput := [n, m] ++ (records H key).flatten

noncomputable def kruskalOutput :=
  [(selected (reordered H key) m).card, m] ++ (sortedRows H key).flatten ++
    flags (reordered H key)

@[simp] theorem kruskalInput_length : (kruskalInput H key).length = 2 + m * 4 := by
  simp only [kruskalInput, List.length_append, List.length_cons, List.length_nil, flat_length]

@[simp] theorem kruskalOutput_length :
    (kruskalOutput H key).length = (kruskalInput H key).length + m := by
  simp only [kruskalOutput, List.length_append, List.length_cons, List.length_nil, rows_flat,
    flags_length, kruskalInput_length]

def space (n m : ℕ) : ℕ := m + m + m + 2*n + m*4

theorem kruskal_input_heap :
    let len := (kruskalInput H key).length
    Assn.list 0 (kruskalInput H key ++ List.replicate (space n m) 0) =
    Assn.list 0 [n, m] * Assn.list 2 (records H key).flatten *
      Assn.list len (List.replicate m 0) *
      Assn.list (len + m) (List.replicate m 0) *
      Assn.list (len + m + m) (List.replicate m 0) *
      Assn.list (len + m + m + m) (List.replicate (2*n) 0) *
      Assn.list (len + m + m + m + 2*n) (List.replicate (m*4) 0) := by
  dsimp only [space, kruskalInput]
  rw [Assn.list_append, Assn.list_append]
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, zero_add, mul_assoc, add_assoc]

theorem kruskal_output_heap :
    Assn.list 0 (kruskalOutput H key) =
      Assn.list 0 [(selected (reordered H key) m).card, m] *
      Assn.list 2 (sortedRows H key).flatten *
      Assn.list (kruskalInput H key).length (flags (reordered H key)) := by
  unfold kruskalOutput
  simp only [Assn.list_append, List.length_append, rows_flat, List.length_cons,
    List.length_nil, zero_add, kruskalInput_length]

def kruskalCost (n m : ℕ) := 5 * msortCost 71 17 m + 50 * m + scanCost n m + 160

set_option maxHeartbeats 1300000 in
theorem kruskalEntry_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (kruskalMain 1 2 3))
    (hplaced : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → p.procs[i]? = kruskal.procs[i]?)
    (hs : (kruskalInput H key).length + space n m < 2 ^ w) (hw : 4 < 2 ^ w) :
    Meets w p f (inputSpec (kruskalInput H key) (space n m)
      (kruskalOutput H key) (kruskalCost n m)) := by
  have hlen := kruskalInput_length H key
  have hout := kruskalOutput_length H key
  have hsort := GraphicMI.Ram.sort_meets (p := p) (f := 1) (mg := 4) (cp := 5) (cs := 6)
    (w := w) (hplaced 1 (by decide) (by decide)) (hplaced 4 (by decide) (by decide))
    (hplaced 5 (by decide) (by decide)) (hplaced 6 (by decide) (by decide))
  have hcol := columns_meets H key (p := p) (f := 2) hw (hplaced 2 (by decide) (by decide))
  have hscan := scan_meets (reordered H key) (p := p) (f := 3)
    (initP := 7) (findP := 8) (unionP := 9) (w := w) (by omega)
    (hplaced 3 (by decide) (by decide)) (hplaced 7 (by decide) (by decide))
    (hplaced 8 (by decide) (by decide)) (hplaced 9 (by decide) (by decide))
  have hU := records_uniform H key
  have hL := records_length H key
  unfold space at hs
  sep_enter
  sep_apply kruskal_input_heap H key
  iterate 2 sep_step
  subst n_1 m_1
  sep_step from (records H key, _, 4, 0)
  iterate 3 sep_step
  subst k
  sep_apply (kruskal_output_heap H key).symm
  sep_run
  rw [kruskalCost, hL]
  omega

theorem kruskalMain_meets {w : ℕ}
    (hs : (kruskalInput H key).length + space n m < 2 ^ w) (hw : 4 < 2 ^ w) :
    Meets w kruskal 0 (inputSpec (kruskalInput H key) (space n m)
      (kruskalOutput H key) (kruskalCost n m)) :=
  kruskalEntry_meets H key rfl (fun _ _ _ => rfl) hs hw

theorem kruskal_fits {c : ℕ} (hc : 2 ≤ c) :
    let input := kruskalInput H key
    input.length + space n m < 2 ^ wordSize c input ∧ 4 < 2 ^ wordSize c input := by
  have hn : n ≤ (kruskalInput H key).foldr max 0 := le_max_left _ _
  have hlen := kruskalInput_length H key
  have hh := (Nat.pow_le_pow_right (by omega) hc).trans_lt
    (pow_lt_two_pow_wordSize (by omega : 1 ≤ c) (kruskalInput H key))
  dsimp only [space]
  constructor <;> refine lt_of_le_of_lt ?_ hh <;> nlinarith

def kruskalBound (n m : ℕ) :=
  25*n + 1792 + m * (1570 * Nat.clog 2 m + 60 * Nat.log 2 n + 3388)

theorem kruskal_runsTo {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize c (kruskalInput H key)) kruskal (kruskalInput H key) ω
        (kruskalOutput H key) t ∧ t ≤ kruskalBound n m := by
  obtain ⟨hs, hw⟩ := kruskal_fits H key hc
  obtain ⟨t, hrun, hcost⟩ := runsTo_inputSpec (kruskalMain_meets H key hs hw) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) (by simp) ω
  refine ⟨t, hrun, hcost.trans_eq ?_⟩
  unfold kruskalCost msortCost scanCost ufFindCost kruskalBound
  ring

end GraphicMI.Ram
