module

public import GraphicMI.Ram.Emit
public import GraphicMI.Ram.FieldBits
import Mathlib.Tactic.Linarith

/-! Assemble the two passes into a verified encoder for the exact input
of the external word-RAM theorem. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

wram_def encodeInstance (cnt lg emit : ℕ) (src,dst,n) {
  t := cnt(src,n)
  k := lg(t)
  k := k + 1
  mem[dst] := k
  stop := emit(src,dst+1,1 <<< k,n)
  return stop
}

def encodeSpec (w : ℕ) : Spec Instance where
  pre I args := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a,b,(fields I).length] ∧ 3 < 2^w ∧
      a + (fields I).length*3 < 2^w ∧ b + I.encode.length < 2^w ∧
      2^I.limbWidth < 2^w⌝ *
    Assn.list a (Field.rows (fields I)) * Assn.free b I.encode.length
  post I args r := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a,b,(fields I).length] ∧ r = b + I.encode.length⌝ * Assn.list b I.encode

def encodeTime (I : Instance) (w : ℕ) :=
  (12*w+133)*(fields I).length + 30*I.encode.length + 12*w+120

theorem encodeInstance_meets {w f cnt lg bl emit one wr : ℕ} {p : Program}
    (hp : p.procs[f]? = some (encodeInstance cnt lg emit))
    (hc : p.procs[cnt]? = some (countBits lg))
    (hl : p.procs[lg]? = some (log2 bl)) (hb : p.procs[bl]? = some bitLength)
    (he : p.procs[emit]? = some (emitAll one)) (ho : p.procs[one]? = some (writeField wr))
    (hr : p.procs[wr]? = some writeInt) :
    Meets w p f ((encodeSpec w).withCost fun I _ => encodeTime I w) := by
  have hcount := countBits_meets (w := w) hc hl hb
  have hlg := log2_meets (w := w) hl (bitLength_meets hb)
  sep_enter I with hw hsrc hdst hk
  have hem := emitAll_meets (w := w) (k := I.limbWidth) he ho hr
  have hlen := congrArg List.length (fields_encode I)
  rw [List.length_cons] at hlen
  have ht : I.bitLength < 2^w :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) I.bitLength).trans hk
  have hs : Nat.size I.bitLength ≤ w := Nat.size_le.mpr ht
  have hwid : I.limbWidth < 2^w := Nat.lt_two_pow_self.trans hk
  have hi : 1 ≤ I.limbWidth := Nat.succ_pos _
  have hwidth : Nat.log 2 I.bitLength + 1 = I.limbWidth := rfl
  have hsh : 1 <<< I.limbWidth = 2^I.limbWidth := by simp [Nat.shiftLeft_eq]
  have hfree : Assn.free b I.encode.length = (b ↦ 0) *
      Assn.free (b+1) (Field.words I.limbWidth (fields I)).length := by
    rw [← hlen,Assn.free_succ]
  have hj : (b ↦ I.limbWidth) * Assn.list (b+1) (Field.words I.limbWidth (fields I)) =
      Assn.list b I.encode := by rw [← fields_encode I,Assn.list_cons]
  have ht' : Field.total (fields I) < 2^w := by rwa [fields_total]
  sep_apply hfree
  sep_step from (fields I) with hv
  rw [fields_total] at hv
  subst_vars
  sep_step from I.bitLength with hlv
  subst_vars
  sep_step
  rw [hk_1,hwidth]
  sep_step
  sep_step from (fields I)
  sep_apply hj
  sep_run
  unfold encodeTime
  push_cast
  nlinarith

end GraphicMI.Ram
