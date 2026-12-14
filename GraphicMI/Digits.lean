module

public import MinCostFlow.Statement.Main

public section

namespace GraphicMI

open MinCostFlow

private theorem digits_le {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (Nat.digits (2 ^ k) n).length ≤ n := by
  have hb : 1 < 2 ^ k := lt_of_le_of_lt hk Nat.lt_two_pow_self
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hdiv := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb
    rw [Nat.digits_eq_cons_digits_div hb hn, List.length_cons]
    exact Nat.succ_le_of_lt ((ih _ hdiv).trans_lt hdiv)

/-- The two header words store the sign and the number of digits. -/
theorem enc_len {k N : ℕ} (hk : 0 < k) (z : ℤ) (hz : z.natAbs ≤ N) :
    (encodeInt k z).length ≤ N + 2 := by
  exact Nat.add_le_add_right ((digits_le hk z.natAbs).trans hz) 2

theorem enc_mem {k N : ℕ} (hk : 0 < k) (z : ℤ) (hz : z.natAbs ≤ N)
    {x : ℕ} (hx : x ∈ encodeInt k z) : x ≤ N + 1 := by
  simp only [encodeInt, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · split <;> omega
  · exact (digits_le hk z.natAbs).trans (hz.trans (Nat.le_succ N))
  · exact (List.le_sum_of_mem hx).trans
      ((Nat.digit_sum_le _ _).trans (hz.trans (Nat.le_succ N)))

theorem le_fold_max {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem fold_max_le {N : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, x ≤ N) :
    xs.foldr max 0 ≤ N := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

end GraphicMI
