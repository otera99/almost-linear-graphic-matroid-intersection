module

public import GraphicMI.Ram.Fields

/-! Dispatch a raw nonnegative field or a signed, variable-length one. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

wram_def writeField (wr : ℕ) (dst, base, tag, sign, x) {
  if tag {
    p := wr(dst, base, sign, x)
    return p
  } else {
    mem[dst] := x
    return dst+1
  }
}

def writeFieldSpec (w k : ℕ) : Spec Field where
  pre x args := ⨆ (dst : ℕ),
    ⌜args = [dst,2^k,x.code,signWord x.val,x.val.natAbs] ∧
      1 ≤ k ∧ 2 < 2^w ∧ dst + (x.emit k).length < 2^w⌝ *
      Assn.free dst (x.emit k).length
  post x args r := ⨆ (dst : ℕ),
    ⌜args = [dst,2^k,x.code,signWord x.val,x.val.natAbs] ∧ r = dst + (x.emit k).length⌝ *
      Assn.list dst (x.emit k)

private theorem signed_free (a n : ℕ) :
    Assn.free a (n+1+1) = (a ↦ 0) * (a+1 ↦ 0) * Assn.list (a+2) (List.replicate n 0) := by
  rw [Assn.free_succ,Assn.free_succ,mul_assoc]
  rfl

theorem writeField_meets {w k f wr : ℕ} {p : Program}
    (hp : p.procs[f]? = some (writeField wr)) (hr : p.procs[wr]? = some writeInt) :
    Meets w p f ((writeFieldSpec w k).withCost fun x _ => 30 * (x.emit k).length + 25) := by
  sep_enter x with hk hw hfit
  cases x with
  | raw n =>
    simp only [Field.emit,Field.code,Field.val,Int.natAbs_natCast,List.length_singleton] at hfit ⊢
    sep_apply Assn.free_succ dst 0
    sep_run
    simp only [Field.emit,Assn.free,List.replicate_zero,Assn.list_nil,mul_one,Assn.list_singleton]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))
  | signed z =>
    have hwrt := writeInt_meets (w := w) (k := k) z hr
    have hl : (encodeInt k z).length = (Nat.digits (2^k) z.natAbs).length + 1 + 1 := rfl
    simp only [Field.emit,Field.code,Field.val,hl] at hfit ⊢
    sep_apply signed_free dst (Nat.digits (2^k) z.natAbs).length
    sep_step
    sep_step from (0,0,List.replicate (Nat.digits (2^k) z.natAbs).length 0)
    sep_apply (list_signed dst k z).symm
    sep_run

    rw [Field.emit,hl]
    omega
end GraphicMI.Ram
