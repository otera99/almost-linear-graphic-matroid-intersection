module

public import GraphicMI.Ram.RestrictPack
public import WordRAM.Std.Sort

/-!
# Restrict a labelled graph on the word RAM

The input is a numbered graph followed by a bitmap in label order.
The output is a graph in the same layout as the input of the forest
program. Labels are packed stably, so two graphs with different
vertex numbering still use the same new labels for the restriction.
-/

@[expose] public section

namespace GraphicMI.Ram.Restrict
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (packP copyP : ℕ) (len) {
  m := mem[1]
  k := packP(m,2,2+m,2+m+m,len,len+m)
  z := copyP(len,2,k)
  z := copyP(len+m,2+k,k)
  mem[1] := k
  return 2+k+k
}

def prog : Program := ⟨[main 1 2,pack,copy]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))

def input := encode G ++ bitmap S

@[simp] theorem input_length : (input G S).length = 2 + m + m + m := by
  rw [input, List.length_append, encode_length, bitmap_length]

theorem encode_heap : Assn.list 0 (encode G) =
    Assn.list 0 [n,m] * Assn.list 2 (srcCells G) * Assn.list (2+m) (dstCells G) := by
  simp only [encode, Assn.list_append, List.length_append, src_length, List.length_cons,
    List.length_nil, zero_add]

theorem split_input :
    let len := (input G S).length
    Assn.list 0 (input G S ++ List.replicate (m+m) 0) =
      Assn.list 0 [n,m] * Assn.list 2 (srcCells G) * Assn.list (2+m) (dstCells G) *
      Assn.list (2+m+m) (bitmap S) * Assn.list len (List.replicate m 0) *
      Assn.list (len+m) (List.replicate m 0) := by
  dsimp only
  rw [Assn.list_append, zero_add, List.replicate_add, Assn.list_append, List.length_replicate]
  unfold input
  rw [Assn.list_append, zero_add, encode_heap, encode_length]
  simp only [mul_assoc]

theorem split_old :
    let xs := srcCells G ++ dstCells G
    Assn.list 2 (srcCells G) * Assn.list (2+m) (dstCells G) =
      Assn.list 2 (xs.take S.card) * Assn.list (2+S.card) ((xs.drop S.card).take S.card) *
      Assn.list (2+S.card+S.card) ((xs.drop S.card).drop S.card) := by
  have hk : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  dsimp only
  rw [list_join 2 (src_length G),
    list_split 2 (h := S.card) (by simp; omega),
    list_split (2+S.card) (h := S.card) (by simp; omega), mul_assoc]

set_option maxHeartbeats 1200000 in
theorem main_meets {w : ℕ} (hs : (input G S).length + (m+m) < 2^w) :
    Meets w prog 0 (inputSpec (input G S) (m+m) (encode (G.restrict (index S))) (120*m+150)) := by
  have hp : prog.procs[0]? = some (main 1 2) := rfl
  have hlen := input_length G S
  have hk : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have hout := encode_length (G.restrict (index S))
  have hsrc := src_length (G.restrict (index S))
  have hdst := dst_length (G.restrict (index S))
  have h₁ : ((srcCells G ++ dstCells G).take S.card).length = S.card := by simp; omega
  have h₂ : (((srcCells G ++ dstCells G).drop S.card).take S.card).length = S.card := by
    simp; omega
  have hpck := pack_meets G S (p := prog) (w := w) (f := 1) (by omega) rfl
  have hcp := copy_meets (p := prog) (w := w) (f := 2) rfl
  sep_enter
  sep_apply split_input G S
  sep_step
  subst m_1
  sep_step
  subst k
  sep_apply Assn.list_append (input G S).length (srcCells (G.restrict (index S)))
    ((List.replicate m 0).drop S.card)
  sep_apply Assn.list_append ((input G S).length+m) (dstCells (G.restrict (index S)))
    ((List.replicate m 0).drop S.card)
  sep_apply split_old G S
  iterate 3 sep_step
  sep_apply (encode_heap (G.restrict (index S))).symm
  sep_run

theorem runs {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize c (input G S)) prog (input G S) ω
      (encode (G.restrict (index S))) t ∧ t ≤ 120*m + 152 := by
  have hs : (input G S).length + (m+m) < 2 ^ wordSize c (input G S) := by
    have hlen := input_length G S
    refine lt_of_le_of_lt ?_ (pow_lt_two_pow_wordSize (by omega) _)
    apply le_trans _ (Nat.pow_le_pow_right (by omega) hc)
    apply le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) 2) 2)
    rw [hlen]
    nlinarith
  exact runsTo_inputSpec (main_meets G S hs) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) (by simp) ω

theorem bits (hn : n ≤ 2*m) :
    wordSize 2 (input G S) ≤ 2 * (Nat.log 2 (m+2) + 4) := by
  have hmax : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ 2*m+1) → xs.foldr max 0 ≤ 2*m+1 := by
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))
  have he := hmax (input G S) (by
    intro x hx
    simp [input, encode, srcCells, dstCells, bitmap] at hx
    rcases hx with rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> try omega
    split <;> omega)
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hs : (input G S).length + (input G S).foldr max 0 + 2 < 2^(Nat.log 2 (m+2)+4) := by
    rw [input_length, show Nat.log 2 (m+2)+4 = Nat.log 2 (m+2)+1+3 by omega, pow_add]
    omega
  apply Nat.mul_le_mul_left
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hs)

theorem presents {V E : Type*} {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}
    (h : Presents H G v f) :
    Presents H (G.restrict (index S)) v ((index S).trans f) :=
  ⟨fun i => h.src (index S i), fun i => h.dst (index S i)⟩

theorem labels {E : Type*} (f : Fin m ↪ E) :
    Finset.univ.map ((index S).trans f) = S.map f := by
  rw [← Finset.map_map, index_image]

theorem correct {V E : Type*} {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}
    (h : Presents H G v f) (hn : n ≤ 2*m) (ω : ℕ → Bool) :
    let xs := input G S
    let K := G.restrict (index S)
    let g := (index S).trans f
    wordSize 2 xs ≤ 2 * (Nat.log 2 (m+2) + 4) ∧
    StrictMono (index S) ∧ Finset.univ.map g = S.map f ∧ Presents H K v g ∧
    ∃ t, RunsTo (wordSize 2 xs) prog xs ω (encode K) t ∧ t ≤ 120*m + 152 :=
  ⟨bits G S hn, index_mono S, labels S f, presents G S h, runs G S le_rfl ω⟩

end GraphicMI.Ram.Restrict
