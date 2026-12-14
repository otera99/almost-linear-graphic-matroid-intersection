module

public import GraphicMI.Ram.Score

/-! A complete deterministic program which returns the value of the
maximum-weight forest. Compared to the bitmap program the caller supplies
one additional word, the upper bound used to complement the weights. -/

@[expose] public section

namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std

wram_def scoreMain (kproc sproc : ℕ) (len) {
  m := mem[1]
  cap := mem[2 + m * 4]
  mem[2 + m * 4] := 0
  j := kproc(2 + m * 4)
  v := sproc(2, 2 + m * 4, m, cap)
  mem[0] := v
  return 1
}

def scoreProg : Program := ⟨[scoreMain 10 11] ++ kruskal.procs.tail ++ [kruskalMain 1 2 3, score]⟩

theorem scoreProg_det : scoreProg.IsDeterministic := by
  intro s hs
  simp only [scoreProg, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with (rfl | h) | rfl | rfl
  · wram_no_rand
  · exact kruskal_det s (List.mem_of_mem_tail h)
  · wram_no_rand
  · wram_no_rand

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ) (B : ℕ)

def scoreInput := kruskalInput H key ++ [B]

@[simp] theorem scoreInput_length : (scoreInput H key B).length = 2 + m*4 + 1 := by
  rw [scoreInput, List.length_append, kruskalInput_length]; rfl

theorem score_heap :
    Assn.list 0 (scoreInput H key B ++ List.replicate (space n m) 0) =
      Assn.list 0 [n,m] * Assn.list 2 (records H key).flatten *
      Assn.list (2 + m*4) [B] *
      Assn.list (2 + m*4 + 1) (List.replicate (space n m) 0) := by
  rw [Assn.list_append, zero_add, scoreInput_length, scoreInput, Assn.list_append,
    zero_add, kruskalInput_length, kruskalInput, Assn.list_append]
  rfl

theorem score_join :
    Assn.list 0 [n,m] * Assn.list 2 (records H key).flatten *
      Assn.list (2 + m*4) [0] *
      Assn.list (2 + m*4 + 1) (List.replicate (space n m) 0) =
    Assn.list 0 (kruskalInput H key ++ List.replicate (space n m) 0) *
      Assn.list (2 + m*4 + space n m) [0] := by
  rw [← score_heap H key 0, scoreInput, List.append_assoc,
    show [0] ++ List.replicate (space n m) 0 = List.replicate (space n m + 1) 0 from
      (List.replicate_succ ..).symm, List.replicate_succ', ← List.append_assoc,
    Assn.list_append, zero_add, List.length_append, kruskalInput_length, List.length_replicate]

theorem first_cell (x m : ℕ) :
    Assn.list 0 [x, m] = Assn.list 0 [x] * Assn.list 1 [m] :=
  Assn.list_append 0 [x] [m]

def scoreCost (n m : ℕ) := kruskalCost n m + 40*m + 100

set_option maxHeartbeats 900000 in
theorem scoreMain_meets {w : ℕ} (hs : (scoreInput H key B).length + space n m < 2 ^ w)
    (hw : 4 < 2 ^ w) (hB : m * B < 2 ^ w) :
    Meets w scoreProg 0 (inputSpec (scoreInput H key B) (space n m)
      [subtotal H key B m] (scoreCost n m)) := by
  have hp : scoreProg.procs[0]? = some (scoreMain 10 11) := rfl
  have hlen := kruskalInput_length H key
  have hlen' := scoreInput_length H key B
  have hplaced : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → scoreProg.procs[i]? = kruskal.procs[i]? := by
    intro i hi hi'
    interval_cases i <;> rfl
  have hk := kruskalEntry_meets H key (p := scoreProg) (f := 10) rfl hplaced (by omega) hw
  have hscore := score_meets H key B (p := scoreProg) (f := 11) hw hB rfl
  have hout := kruskal_output_heap H key
  rw [hlen] at hout
  sep_enter
  sep_apply score_heap H key B
  sep_step
  subst m_1
  iterate 2 sep_step
  subst cap
  sep_apply score_join H key
  sep_step from ()
  sep_apply hout
  sep_step from ()
  sep_step
  sep_apply first_cell (subtotal H key B m) m
  sep_run
  unfold scoreCost
  omega

private theorem max_ge (xs : List ℕ) (b : ℕ) (hb : b ∈ xs) : b ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem score_fits {c : ℕ} (hc : 2 ≤ c) :
    let xs := scoreInput H key B
    xs.length + space n m < 2 ^ wordSize c xs ∧
    4 < 2 ^ wordSize c xs ∧ m * B < 2 ^ wordSize c xs := by
  let xs := scoreInput H key B
  have hn : n ≤ xs.foldr max 0 := max_ge xs n (by simp [xs, scoreInput, kruskalInput])
  have hb : B ≤ xs.foldr max 0 := max_ge xs B (by simp [xs, scoreInput])
  have hlen : xs.length = 2 + m * 4 + 1 := scoreInput_length H key B
  have hh := (Nat.pow_le_pow_right (by omega) hc).trans_lt
    (pow_lt_two_pow_wordSize (by omega : 1 ≤ c) xs)
  have hm : m ≤ xs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · change xs.length + space n m < _
    unfold space
    refine lt_of_le_of_lt ?_ hh
    nlinarith
  · refine lt_of_le_of_lt ?_ hh
    nlinarith
  · refine (Nat.mul_le_mul hm hb).trans_lt ?_
    refine lt_of_le_of_lt ?_ hh
    nlinarith

theorem score_runsTo {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    let xs := scoreInput H key B
    ∃ t, RunsTo (wordSize c xs) scoreProg xs ω [subtotal H key B m] t ∧
      t ≤ kruskalBound n m + 40*m + 100 := by
  obtain ⟨hs, hw, hb⟩ := score_fits H key B hc
  obtain ⟨t, hrun, hcost⟩ := runsTo_inputSpec (scoreMain_meets H key B hs hw hb) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) (by simp) ω
  refine ⟨t, hrun, hcost.trans_eq ?_⟩
  unfold scoreCost kruskalCost msortCost scanCost ufFindCost kruskalBound
  ring

variable {V E : Type*} {G : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}

/-- An exact unsigned one-word maximum over forests. In particular a
negative optimum need never be represented, since the empty forest is legal. -/
theorem score_correct (h : Presents G H v f) (u : E → ℤ)
    (hB : ∀ i, u (f i) ≤ (B : ℤ)) (hcover : ∀ x, 0 < u x → ∃ i, f i = x)
    {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    let xs := scoreInput H (prices f u B) B
    ∃ z t, RunsTo (wordSize c xs) scoreProg xs ω [z] t ∧
      t ≤ kruskalBound n m + 40*m + 100 ∧
      (∃ S, G.Forest S ∧ (∑ i ∈ S, u i) = (z : ℤ)) ∧
      ∀ T, G.Forest T → (∑ i ∈ T, u i) ≤ (z : ℤ) := by
  let k := prices f u B
  let g := (permute k).trans f
  have hs : ∀ i j, i ≤ j → 0 < u (g j) → u (g j) ≤ u (g i) := by
    intro i j hij hj
    have hle : k (permute k i) ≤ k (permute k j) := permute_mono k hij
    have hbound : u (g j) ≤ (B : ℤ) := hB _
    change B - (u (g i)).toNat ≤ B - (u (g j)).toNat at hle
    omega
  have hc' : ∀ x, 0 < u x → ∃ i, g i = x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hcover x hx
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective (permute k).injective i
    exact ⟨j, congrArg f hj⟩
  let S := ((selected (reordered H k) m).map g).filter fun e => 0 < u e
  have hv : (∑ i ∈ S, u i) = (subtotal H k B m : ℤ) := by
    rw [subtotal_eq, Nat.cast_sum, Finset.sum_filter, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : u (g i) ≤ (B : ℤ) := hB _
    change (if 0 < u (g i) then u (g i) else 0) =
      ((B - (B - (u (g i)).toNat) : ℕ) : ℤ)
    split <;> omega
  obtain ⟨hS, hopt⟩ := (presents_reordered H k h).weighted_int u hs hc'
  obtain ⟨t, hrun, hcost⟩ := score_runsTo H k B hc ω
  exact ⟨_, t, hrun, hcost, ⟨S, hS, hv⟩, fun T hT => (hopt T hT).trans_eq hv⟩

end GraphicMI.Ram
