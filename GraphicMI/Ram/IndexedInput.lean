module

public import GraphicMI.Ram.IndexedNames
public import GraphicMI.Ram.Restrict

/-!
# Input layout and word bounds for the packing test

An index is stored once per label and need only be polynomial in m for
the logarithmic width bound. The cost does not depend on its magnitude.
-/

@[expose] public section

namespace GraphicMI.Ram.Indexed
open WordRAM WordRAM.Sep WordRAM.Std

variable {n m k : ℕ} (G : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)
  (S : Finset (Fin m))

def input := encode G ++ colors c ++ Restrict.bitmap S
def extra (m s : ℕ) := m + m + (m+m)*2 + (m+m)*2 + 2*s

@[simp] theorem input_length : (input G c S).length = 2+m+m+m+m := by
  simp only [input, List.length_append, encode_length, colors_length, Restrict.bitmap_length]

theorem split_input (s : ℕ) :
    let a := (input G c S).length
    let b := a + m + m
    let l := (m+m)*2
    Assn.list 0 (input G c S ++ List.replicate (extra m s) 0) =
      Assn.list 0 [n,m] * Assn.list 2 (srcCells G) * Assn.list (2+m) (dstCells G) *
      Assn.list (2+m+m) (colors c) * Assn.list (2+m+m+m) (Restrict.bitmap S) *
      Assn.list a (List.replicate m 0) * Assn.list (a+m) (List.replicate m 0) *
      Assn.list b (List.replicate l 0) * Assn.list (b+l) (List.replicate l 0) *
      Assn.list (b+l+l) (List.replicate (2*s) 0) := by
  dsimp only
  rw [Assn.list_append, zero_add]
  simp only [extra, input, List.replicate_add, Assn.list_append, List.length_append,
    List.length_replicate, encode_length, colors_length,
    Restrict.encode_heap, zero_add, Nat.add_assoc, mul_assoc]

theorem fits {s : ℕ} (hs : s ≤ 2*m) :
    (input G c S).length + extra m s < 2 ^ wordSize 2 (input G c S) := by
  refine lt_of_le_of_lt ?_ (pow_lt_two_pow_wordSize (by decide) _)
  apply le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) 2) 2)
  rw [input_length, extra]
  nlinarith

theorem code_fits (i : Fin m) :
    (c i).val * n + n < 2 ^ wordSize 2 (input G c S) := by
  have hn : n ≤ (input G c S).foldr max 0 := by simp [input, encode]
  have hc : (c i).val ≤ (input G c S).foldr max 0 := by
    have h : (c i).val ∈ input G c S := List.mem_append_left _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))
    clear hn
    generalize input G c S = xs at *
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      rcases List.mem_cons.mp h with h | h
      · exact h.trans_le (le_max_left _ _)
      · exact (ih h).trans (le_max_right _ _)
  refine lt_of_le_of_lt ?_ (pow_lt_two_pow_wordSize (by decide) _)
  rw [← Nat.succ_mul, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem bits {d : ℕ} (hn : n ≤ 2*m) (hc : ∀ i, (c i).val ≤ (m+2)^d) :
    wordSize 2 (input G c S) ≤ 2 * ((d+3) * (Nat.log 2 (m+2) + 1) + 1) := by
  have hmax : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ 2*m + (m+2)^d) →
      xs.foldr max 0 ≤ 2*m + (m+2)^d := by
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h _ List.mem_cons_self) (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))
  have hd : 1 ≤ (m+2)^d := Nat.one_le_pow d _ (by omega)
  have he := hmax (input G c S) (by
    intro x hx
    simp [input, encode, srcCells, dstCells, colors, Restrict.bitmap] at hx
    rcases hx with rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · omega
    · omega
    · omega
    · omega
    · exact (hc i).trans (Nat.le_add_left _ _)
    · split <;> omega)
  have hs : (input G c S).length + (input G c S).foldr max 0 + 2 ≤ (m+2)^(d+3) := by
    have h₃ : 4 + 6*m + 1 ≤ (m+2)^3 := by nlinarith [Nat.zero_le (m^3)]
    rw [input_length, pow_add]
    nlinarith
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  have hp : (m+2)^(d+3) ≤ 2^((d+3) * (Nat.log 2 (m+2) + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h.le _
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hs.trans hp)).trans_eq
    (Nat.log_pow (by decide) _)) 1

end GraphicMI.Ram.Indexed
