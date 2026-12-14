module

public import GraphicMI.Ram.Encoding
public import WordRAM.Std.Array

/-! Reconstruct an unsigned flow value in a single host word, starting
with the highest limb. This includes solver outputs equal to zero. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

wram_def readNat (src, base) {
  i := mem[src + 1]
  acc := 0
  while i {
    i := i - 1
    acc := mem[src + 2 + i] + base * acc
  }
  return acc
}

def readNatSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (B,xs) args => ⨆ (src : ℕ),
    ⌜args = [src,B] ∧ 1 < B ∧ 2 < 2^w ∧ Nat.ofDigits B xs < 2^w⌝ *
    (src ↦ 0) * (src+1 ↦ xs.length) * Assn.list (src+2) xs
  post := fun (B,xs) args r => ⨆ (src : ℕ),
    ⌜args = [src,B] ∧ r = Nat.ofDigits B xs⌝ *
    (src ↦ 0) * (src+1 ↦ xs.length) * Assn.list (src+2) xs

private theorem high_le (B : ℕ) (hB : 1 < B) (xs : List ℕ) (i : ℕ) :
    Nat.ofDigits B (xs.drop i) ≤ Nat.ofDigits B xs := by
  have h : Nat.ofDigits B (xs.take i ++ xs.drop i) = Nat.ofDigits B xs := by simp
  rw [Nat.ofDigits_append] at h
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < B))).trans
    ((Nat.le_add_left _ _).trans_eq h)

theorem readNat_meets {w f : ℕ} {p : Program} (hp : p.procs[f]? = some readNat) :
    Meets w p f ((readNatSpec w).withCost fun x _ => 30 * x.2.length + 25) := by
  sep_enter ⟨B,xs⟩
  sep_run
  sep_while (fun i : ℕ => (⟨[src,B,i,Nat.ofDigits B (xs.drop i)], i ≤ xs.length,
    30*i + 8, [src ↦ 0,src+1 ↦ xs.length,Assn.list (src+2) xs]⟩ : SInv))
    (fun i => i) from xs.length with i
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    have hj : j < xs.length := hinv
    have he : Nat.ofDigits B (xs.drop j) = xs[j] + B * Nat.ofDigits B (xs.drop (j+1)) := by
      rw [List.drop_eq_getElem_cons hj, Nat.ofDigits_cons]
    have hs := high_le B (by omega) xs j
    sep_run
  · sep_run

theorem output_digits (k x : ℕ) :
    encodeInt k (x : ℤ) = 0 :: (Nat.digits (2^k) x).length :: Nat.digits (2^k) x ∧
    Nat.ofDigits (2^k) (Nat.digits (2^k) x) = x := by
  simp [encodeInt,Nat.ofDigits_digits]

end GraphicMI.Ram
