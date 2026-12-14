module

public import GraphicMI.Ram.Fields
import Mathlib.Tactic.Linarith

/-! Count exactly the bits used in the solver's definition of limbWidth,
including signs and zero fields. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std

wram_def countBits (lg : ℕ) (a,n) {
  s := 0
  r := 0
  for i in 0 .. n {
    r := lg(mem[a + (i * 3 + 2)])
    s := s + r + 2
  }
  return s
}

def countBitsSpec (w : ℕ) : Spec (List Field) where
  pre xs args := ⨆ (a : ℕ), ⌜args = [a,xs.length] ∧ 3 < 2^w ∧ Field.total xs < 2^w⌝ *
    Assn.list a (Field.rows xs)
  post xs args r := ⨆ (a : ℕ), ⌜args = [a,xs.length] ∧ r = Field.total xs⌝ *
    Assn.list a (Field.rows xs)

theorem countBits_meets {w f lg bl : ℕ} {p : Program}
    (hp : p.procs[f]? = some (countBits lg))
    (hl : p.procs[lg]? = some (log2 bl)) (hb : p.procs[bl]? = some bitLength) :
    Meets w p f ((countBitsSpec w).withCost fun xs _ => (12*w+58)*xs.length+25) := by
  have hlg := log2_meets (w := w) hl (bitLength_meets hb)
  sep_enter xs with hw htot
  have hlen := Field.rows_length xs
  sep_step
  sep_step
  sep_for (fun i (r : ℕ) => ⟨[a,xs.length,Field.total (xs.take i),r,i],i ≤ xs.length,
    (12*w+45)*(xs.length-i)+6,[Assn.list a (Field.rows xs)]⟩) with r
  · have hrow : (Field.rows xs)[i*3+2]'(by omega) = xs[i].val.natAbs :=
      Field.record_at xs hhi (by decide : 2 < 3)
    have hnext := Field.total_succ xs hhi
    have hlt := (Field.total_take_le xs (i+1)).trans_lt htot
    sep_run
    all_goals rw [hrow] at hr_1
    all_goals try omega
    have hd : Nat.size (Field.rows xs)[i*3+2] ≤ w :=
      Nat.size_le.mpr (hatom _ (List.getElem_mem _))
    push_cast
    nlinarith
  · sep_run

end GraphicMI.Ram
