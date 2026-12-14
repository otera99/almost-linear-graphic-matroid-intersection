module

public import MinCostFlow.Statement.Main

public section

namespace GraphicMI

open WordRAM

/-- A polynomial bound on the encoded length and largest input number gives
a logarithmic word size in the original number of labels. -/
theorem word_bound (c m d : ℕ) (xs : List ℕ)
    (h : xs.length + xs.foldr max 0 + 2 ≤ 100 * ((m + 2) ^ d + 2) ^ 2) :
    wordSize c xs ≤ (c * (2 * d + 16)) * (Nat.log 2 (m + 2) + 1) := by
  let L := Nat.log 2 (m + 2) + 1
  have hbase : m + 2 ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hd : (m + 2) ^ d + 2 ≤ 3 * (2 ^ L) ^ d := by
    have hpow := Nat.pow_le_pow_left hbase d
    have hpos : 0 < (2 ^ L) ^ d := Nat.pow_pos (Nat.pow_pos (by decide))
    omega
  have hsize : xs.length + xs.foldr max 0 + 2 ≤ 2 ^ (10 + 2 * d * L) := calc
    _ ≤ 100 * ((m + 2) ^ d + 2) ^ 2 := h
    _ ≤ 100 * (3 * (2 ^ L) ^ d) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = 900 * ((2 ^ L) ^ d) ^ 2 := by
      rw [mul_pow, ← Nat.mul_assoc, show 100 * 3 ^ 2 = 900 by decide]
    _ ≤ 2 ^ 10 * ((2 ^ L) ^ d) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      rw [pow_add 2 10, show 2 * d * L = L * d * 2 by ac_rfl, pow_mul 2 (L * d), pow_mul 2 L]
  have hlog := Nat.log_mono_right (b := 2) hsize
  rw [Nat.log_pow (by decide)] at hlog
  rw [wordSize, Nat.mul_assoc c]
  apply Nat.mul_le_mul_left
  change _ ≤ (2 * d + 16) * L
  rw [Nat.add_mul]
  have hL : 1 ≤ L := Nat.succ_pos _
  omega

end GraphicMI
