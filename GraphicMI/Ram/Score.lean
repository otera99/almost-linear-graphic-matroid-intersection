module

public import GraphicMI.Ram.KruskalWeighted

/-! Sum the positive weights of selected records using one pass.
Subtraction and multiplication operate on unsigned words. -/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM WordRAM.Std WordRAM.Sep

wram_def score (a, bit, m, cap) {
  acc := 0
  for i in 0 .. m {
    acc := acc + mem[bit + i] * (cap - mem[a + i * 4])
  }
  return acc
}

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ) (B : ℕ)

noncomputable def subtotal (j : ℕ) :=
  ∑ i ∈ earlier (m := m) j,
    if i ∈ selected (reordered H key) m then B - key (permute key i) else 0

@[simp] theorem subtotal_zero : subtotal H key B 0 = 0 := by simp [subtotal]

theorem subtotal_step (i : ℕ) (hi : i < m) :
    subtotal H key B (i + 1) = subtotal H key B i +
      (flags (reordered H key))[i]'(by simpa using hi) *
        (B - (sortedRows H key).flatten[i * 4]'(by rw [rows_flat]; omega)) := by
  let j : Fin m := ⟨i, hi⟩
  have hkey : (sortedRows H key).flatten[i * 4]'(by rw [rows_flat]; omega) =
      key (permute key j) := get_field H key j 0 (by decide)
  unfold subtotal
  rw [earlier_succ j, Finset.sum_insert (by simp), hkey, Nat.add_comm]
  simp [flags, j]

theorem subtotal_bound (i : ℕ) :
    subtotal H key B i ≤ m * B := by
  unfold subtotal
  refine (Finset.sum_le_sum (g := fun _ => B) ?_).trans ?_
  · intro j _
    split <;> omega
  · simp only [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((earlier (m := m) i).card_le_univ.trans_eq (by simp))

theorem subtotal_eq :
    subtotal H key B m = ∑ i ∈ selected (reordered H key) m, (B - key (permute key i)) := by
  rw [subtotal, earlier_all, ← Finset.sum_filter]
  simp

noncomputable def scoreSpec : Spec Unit where
  pre := fun _ args => ⨆ (a : ℕ) (bit : ℕ), ⌜args = [a, bit, m, B]⌝ *
    Assn.list a (sortedRows H key).flatten * Assn.list bit (flags (reordered H key))
  post := fun _ _ v => ⌜v = subtotal H key B m⌝

theorem score_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hB : m * B < 2 ^ w) (hp : p.procs[f]? = some score) :
    Meets w p f ((scoreSpec H key B).withCost fun _ _ => 40 * m + 20) := by
  have hr := rows_flat H key
  have hf := flags_length (reordered H key)
  sep_enter
  sep_step
  sep_for fun i => ⟨[a, bit, m, B, subtotal H key B i, i], i ≤ m, 28 * (m-i) + 5,
    [Assn.list a (sortedRows H key).flatten, Assn.list bit (flags (reordered H key))]⟩
  · have he := subtotal_step H key B i hhi
    have hlt := (subtotal_bound H key B (i + 1)).trans_lt hB
    sep_run
  · sep_run

end GraphicMI.Ram
