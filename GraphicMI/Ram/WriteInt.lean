module

public import GraphicMI.Ram.Encoding
public import WordRAM.Std.Bits
public import WordRAM.Std.Array

/-! Emit the exact signed integer representation used by the flow
solver. The host word can hold the magnitude and the limb base. -/

@[expose] public section
namespace GraphicMI.Ram
open MinCostFlow WordRAM WordRAM.Sep WordRAM.Std

wram_def writeInt (dst, base, sign, x) {
  mem[dst] := sign
  i := 0
  while x {
    mem[dst + 2 + i] := x % base
    x := x / base
    i := i + 1
  }
  mem[dst + 1] := i
  return dst + 2 + i
}

def signWord (z : ℤ) : ℕ := if z < 0 then 1 else 0

def writeIntSpec (w k : ℕ) (z : ℤ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (u,v,xs) args => ⨆ (dst : ℕ),
    ⌜args = [dst, 2^k, signWord z, z.natAbs] ∧ 1 ≤ k ∧ 2 < 2^w ∧
      xs.length = (Nat.digits (2^k) z.natAbs).length ∧
      dst + 2 + xs.length < 2^w⌝ *
      (dst ↦ u) * (dst+1 ↦ v) * Assn.list (dst+2) xs
  post := fun _ args r => ⨆ (dst : ℕ),
    ⌜args = [dst, 2^k, signWord z, z.natAbs] ∧
      r = dst + 2 + (Nat.digits (2^k) z.natAbs).length⌝ *
    (dst ↦ signWord z) * (dst+1 ↦ (Nat.digits (2^k) z.natAbs).length) *
    Assn.list (dst+2) (Nat.digits (2^k) z.natAbs)

theorem list_signed (a k : ℕ) (z : ℤ) :
    Assn.list a (encodeInt k z) =
      (a ↦ signWord z) * (a+1 ↦ (Nat.digits (2^k) z.natAbs).length) *
      Assn.list (a+2) (Nat.digits (2^k) z.natAbs) := by
  simp only [encodeInt,signWord,Assn.list_cons,mul_assoc]

private theorem peel {xs : List ℕ} {i n B : ℕ} (hb : 1 < B) (hn : n ≠ 0)
    (h : xs.drop i = Nat.digits B n) :
    i < xs.length ∧ xs.drop (i+1) = Nat.digits B (n/B) ∧
      ∀ hi : i < xs.length, xs[i] = n%B := by
  rw [Nat.digits_eq_cons_digits_div hb hn] at h
  have hi : i < xs.length := by
    have hh := congrArg List.length h
    rw [List.length_drop,List.length_cons] at hh
    omega
  rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at h
  exact ⟨hi,h.2,fun _ => h.1⟩

theorem writeInt_meets {w k f : ℕ} {p : Program} (z : ℤ)
    (hp : p.procs[f]? = some writeInt) :
    Meets w p f ((writeIntSpec w k z).withCost fun _ _ =>
      30 * (Nat.digits (2^k) z.natAbs).length + 40) := by
  sep_enter ⟨u,v,xs⟩
  sep_run
  sep_while (fun q : ℕ × ℕ => (⟨[dst,2^k,signWord z,q.1,q.2],
    q.2 ≤ (Nat.digits (2^k) z.natAbs).length ∧ (Nat.digits (2^k) z.natAbs).drop q.2 = Nat.digits (2^k) q.1,
    30 * ((Nat.digits (2^k) z.natAbs).length-q.2) + 22, [dst ↦ signWord z,dst+1 ↦ v,
    Assn.list (dst+2) ((Nat.digits (2^k) z.natAbs).take q.2 ++ xs.drop q.2)]⟩ : SInv))
    (fun q => (Nat.digits (2^k) z.natAbs).length-q.2) from (z.natAbs,0) with ⟨x,i⟩
  · obtain ⟨hi,hd,he⟩ := peel (lt_of_le_of_lt h (Nat.lt_two_pow_self)) hcond hinv_1
    have he' := he hi
    sep_run
    exact set_take_append_drop hi (by omega) he'
  · have hh := congrArg List.length hinv_1
    simp only [Nat.digits_zero,List.length_nil,List.length_drop] at hh
    sep_run
    exact take_append_drop_eq (by omega) (by omega)
end GraphicMI.Ram
