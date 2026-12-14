module

public import GraphicMI.Ram.CompactScatter
public import GraphicMI.Ram.Columns

/-!
# Compact vertex numbering on the word RAM

Input layout is the zero placeholder for the vertex count, m, all
source names, then all destination names. Output is directly in the
format accepted by the spanning-forest program. A vertex occurring in
both columns receives one number regardless of its multiplicity.
-/

@[expose] public section

namespace GraphicMI.Ram.Compact
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (tagP sortP scatterP : ℕ) (len) {
  m := mem[1]
  l := m + m
  z := tagP(2,l,len)
  z := sortP(len,len + l * 2,l,2,0)
  n := scatterP(len,l,2)
  mem[0] := n
  return len
}

def prog : Program :=
  ⟨[main 1 2 3,tag,msortRec 4 5 2,scatter,mergeRec 6,copy,copySlice]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {m : ℕ} (key : Fin (m+m) → ℕ)

def input := [0,m] ++ List.ofFn key
def result := [(names key).card,m] ++ compacted key
def extra (l : ℕ) := l*2 + l*2

@[simp] theorem input_length : (input key).length = 2 + (m+m) := by
  rw [input, List.length_append, List.length_ofFn]; rfl

@[simp] theorem result_length : (result key).length = (input key).length := by
  rw [result, List.length_append, compacted_length, input_length]; rfl

theorem split_input :
    let len := (input key).length
    Assn.list 0 (input key ++ List.replicate (extra (m+m)) 0) =
      Assn.list 0 [0,m] * Assn.list 2 (List.ofFn key) *
      Assn.list len (List.replicate ((m+m)*2) 0) *
      Assn.list (len + (m+m)*2) (List.replicate ((m+m)*2) 0) := by
  dsimp only [extra]
  rw [Assn.list_append, zero_add, List.replicate_add, Assn.list_append, List.length_replicate]
  simp only [input, Assn.list_append, List.length_cons, List.length_nil, zero_add, mul_assoc]

theorem split_result : Assn.list 0 (result key) =
    Assn.list 0 [(names key).card,m] * Assn.list 2 (compacted key) := by
  rw [result, Assn.list_append]
  rfl

def cost (l : ℕ) := 3 * msortCost 71 17 l + 125*l + 160

set_option maxHeartbeats 1200000 in
theorem main_meets {w : ℕ} (hs : (input key).length + extra (m+m) < 2^w)
    (hw : 2 < 2^w) :
    Meets w prog 0 (inputSpec (input key) (extra (m+m)) (result key) (cost (m+m))) := by
  have hp : prog.procs[0]? = some (main 1 2 3) := rfl
  have htag := tag_meets key (p := prog) (f := 1) hw rfl
  have hsort := GraphicMI.Ram.sort_meets (p := prog) (f := 2) (mg := 4) (cp := 5) (cs := 6)
    (w := w) rfl rfl rfl rfl
  have hsct := scatter_meets key (p := prog) (f := 3) hw rfl
  have hlen := input_length key
  have hres := result_length key
  have hU := pairs_uniform key
  have hL := pairs_length key
  unfold extra at hs
  sep_enter
  sep_apply split_input key
  iterate 2 sep_step
  subst m_1
  sep_step
  sep_step from (pairs key, _, 2, 0)
  sep_step from ()
  sep_step
  subst n
  sep_apply (split_result key).symm
  sep_run
  rw [cost, hL]
  omega

def bound (m : ℕ) := 1884*m*Nat.clog 2 (m+m) + 4018*m + 1104

theorem runs {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize c (input key)) prog (input key) ω (result key) t ∧ t ≤ bound m := by
  have hlen := input_length key
  have hh := (Nat.pow_le_pow_right (by omega) hc).trans_lt
    (pow_lt_two_pow_wordSize (by omega : 1 ≤ c) (input key))
  have hsq := (Nat.pow_le_pow_left (show 2 + (m+m) + 2 ≤
      (input key).length + (input key).foldr max 0 + 2 by omega) 2).trans_lt hh
  have hw : 2 < 2 ^ wordSize c (input key) :=
    (show 2 ≤ 2 + (m+m) + 2 by omega).trans_lt
      ((Nat.le_self_pow (by decide) _).trans_lt hsq)
  have hs : (input key).length + extra (m+m) < 2 ^ wordSize c (input key) := by
    rw [hlen, extra]
    exact lt_of_le_of_lt (by nlinarith) hsq
  obtain ⟨t, hr, ht⟩ := runsTo_inputSpec (main_meets key hs hw) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) (by simp) ω
  refine ⟨t, hr, ht.trans_eq ?_⟩
  unfold cost bound msortCost
  ring

theorem bits {d : ℕ} (hkey : ∀ i, key i ≤ (m+2)^d) :
    wordSize 2 (input key) ≤ 2 * ((d+3) * (Nat.log 2 (m+2) + 1) + 1) := by
  have hmax : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ m + (m+2)^d) → xs.foldr max 0 ≤ m + (m+2)^d := by
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))
  have he := hmax (input key) (by
    intro x hx
    simp [input] at hx
    rcases hx with rfl | rfl | ⟨i,rfl⟩
    · omega
    · omega
    · exact (hkey i).trans (Nat.le_add_left _ _))
  have hs : (input key).length + (input key).foldr max 0 + 2 ≤ (m+2)^(d+3) := by
    have hd : 1 ≤ (m+2)^d := Nat.one_le_pow d _ (by omega)
    have h₃ : 4 + 3*m + 1 ≤ (m+2)^3 := by nlinarith [Nat.zero_le (m^3)]
    rw [input_length, pow_add]
    nlinarith
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  have hp : (m+2)^(d+3) ≤ 2^((d+3) * (Nat.log 2 (m+2) + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h.le _
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hs.trans hp)).trans_eq
    (Nat.log_pow (by decide) _)) 1

theorem correct {V E : Type*} (G : LGraph V E) (f : Fin m ↪ E) (name : V → ℕ)
    (h : Faithful G f name) {d : ℕ} (hkey : ∀ i, values G f name i ≤ (m+2)^d) (ω : ℕ → Bool) :
    let xs := input (values G f name)
    wordSize 2 xs ≤ 2 * ((d+3) * (Nat.log 2 (m+2) + 1) + 1) ∧
    ∃ n ≤ 2*m, ∃ (H : LGraph (Fin n) (Fin m)) (v : Fin n ↪ V) (t : ℕ),
      Presents G H v f ∧ RunsTo (wordSize 2 xs) prog xs ω (encode H) t ∧ t ≤ bound m := by
  obtain ⟨v,hv⟩ := presents G f name h
  obtain ⟨t,hr,ht⟩ := runs (values G f name) (c := 2) le_rfl ω
  rw [result, compacted_graph, ← List.append_assoc] at hr
  exact ⟨bits _ hkey, _, (card_le _).trans_eq (two_mul m).symm, _, v, t, hv, hr, ht⟩

end GraphicMI.Ram.Compact
