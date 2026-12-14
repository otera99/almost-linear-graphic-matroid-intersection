module

public import GraphicMI.Ram.KruskalWeighted

/-! Bounds in terms of edge count alone for a compact presentation.
The program and its cost do not depend on a polynomial degree bound
for the keys. That degree enters only the word size. -/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM

variable {n m : ℕ} (H : LGraph (Fin n) (Fin m)) (key : Fin m → ℕ)

theorem kruskalBound_le (hn : n ≤ 2*m) :
    kruskalBound n m ≤ 6000 * (m + 1) * (Nat.log 2 (m + 2) + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  have hm : Nat.clog 2 m ≤ Nat.log 2 (m + 2) + 1 :=
    Nat.clog_le_of_le_pow (by omega)
  have hl : Nat.log 2 n ≤ Nat.log 2 (m + 2) + 2 := by
    apply (Nat.log_mono_right (b := 2)
      (show n ≤ 2 ^ (Nat.log 2 (m + 2) + 1 + 1) by rw [pow_succ]; omega)).trans_eq
    rw [Nat.log_pow (by decide)]
  unfold kruskalBound
  nlinarith

private theorem fold_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    exact max_le (h x List.mem_cons_self) (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))

theorem kruskalInput_max {B : ℕ} (hn : n ≤ 2*m) (hk : ∀ i, key i ≤ B) :
    (kruskalInput H key).foldr max 0 ≤ B + 2*m := by
  apply fold_le
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp at hx
    omega
  obtain ⟨r, hr, hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  have := hk i
  simp [row] at hx
  omega

theorem kruskal_wordSize {d : ℕ} (c : ℕ) (hn : n ≤ 2*m) (hk : ∀ i, key i ≤ (m+2)^d) :
    wordSize c (kruskalInput H key) ≤
      c * ((d + 3) * (Nat.log 2 (m + 2) + 1) + 1) := by
  have hmax := kruskalInput_max H key hn hk
  have hsize : (kruskalInput H key).length + (kruskalInput H key).foldr max 0 + 2 ≤
      (m+2)^(d+3) := by
    rw [kruskalInput_length, pow_add]
    have hd : 1 ≤ (m+2)^d := Nat.one_le_pow d _ (by omega)
    have he : 4 + 6*m + 1 ≤ (m+2)^3 := by nlinarith [Nat.zero_le (m^3)]
    nlinarith
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  have hp : (m+2)^(d+3) ≤ 2^((d+3) * (Nat.log 2 (m+2) + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h.le _
  unfold wordSize
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hsize.trans hp)).trans_eq
    (Nat.log_pow (by decide) _)) 1

end GraphicMI.Ram
