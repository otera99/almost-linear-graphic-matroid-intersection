module

public import GraphicMI.Ram.WriteField
import Mathlib.Tactic.Linarith

/-! The second pass emits all solver fields consecutively, starting
from a fixed-width record array. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std

namespace Field

def atPos (a k : ℕ) (xs : List Field) (i : ℕ) := a + (words k (xs.take i)).length

def leftLen (k : ℕ) (xs : List Field) (i : ℕ) := (words k (xs.drop i)).length

theorem atPos_le (a k : ℕ) (xs : List Field) (i : ℕ) :
    atPos a k xs i ≤ a + (words k xs).length := by
  have h : words k xs = words k (xs.take i) ++ words k (xs.drop i) := by
    rw [words,words,words,← List.flatMap_append,List.take_append_drop]
  rw [atPos,h,List.length_append]
  omega

theorem atPos_succ (a k : ℕ) (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    atPos a k xs (i+1) = atPos a k xs i + (xs[i].emit k).length := by
  simp only [atPos,words,List.take_add_one,List.getElem?_eq_getElem hi,Option.toList_some,
    List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.add_assoc]

theorem leftLen_succ (k : ℕ) (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    leftLen k xs i = (xs[i].emit k).length + leftLen k xs (i+1) := by
  rw [leftLen,List.drop_eq_getElem_cons hi,words,List.flatMap_cons,List.length_append]
  rfl

theorem openRow (a : ℕ) (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    let p := a + i*3
    Assn.list p (rows (xs.drop i)) =
      (p ↦ xs[i].code) * (p+1 ↦ signWord xs[i].val) * (p+2 ↦ xs[i].val.natAbs) *
      Assn.list (a + (i+1)*3) (rows (xs.drop (i+1))) := by
  dsimp only
  rw [row_split a xs hi]
  simp only [record,Assn.list_cons,Assn.list_nil,mul_one,mul_assoc]

theorem openFree (a k : ℕ) (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    Assn.free (atPos a k xs i) (leftLen k xs i) =
      Assn.free (atPos a k xs i) (xs[i].emit k).length *
      Assn.free (atPos a k xs (i+1)) (leftLen k xs (i+1)) := by
  rw [atPos_succ a k xs hi, leftLen_succ k xs hi, Assn.free_add']

theorem closeRow (a k : ℕ) (xs : List Field) {i : ℕ} (hi : i < xs.length) :
    Assn.list a (words k (xs.take i)) * Assn.list (atPos a k xs i) (xs[i].emit k) =
    Assn.list a (words k (xs.take (i+1))) := by
  simp only [atPos,words,List.take_add_one,List.getElem?_eq_getElem hi,Option.toList_some,
    List.flatMap_append,List.flatMap_singleton,Assn.list_append]

end Field

wram_def emitAll (one : ℕ) (src,dst,base,n) {
  for i in 0 .. n {
    dst := one(dst,base,mem[src],mem[src+1],mem[src+2])
    src := src+3
  }
  return dst
}

def emitAllSpec (w k : ℕ) : Spec (List Field) where
  pre xs args := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a,b,2^k,xs.length] ∧ 1 ≤ k ∧ 3 < 2^w ∧
      a + xs.length*3 < 2^w ∧ b + (Field.words k xs).length < 2^w⌝ *
    Assn.list a (Field.rows xs) * Assn.free b (Field.words k xs).length
  post xs args r := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a,b,2^k,xs.length] ∧ r = b + (Field.words k xs).length⌝ *
    Assn.list b (Field.words k xs)

theorem emitAll_meets {w k f one wr : ℕ} {p : Program}
    (hp : p.procs[f]? = some (emitAll one)) (ho : p.procs[one]? = some (writeField wr))
    (hr : p.procs[wr]? = some writeInt) :
    Meets w p f ((emitAllSpec w k).withCost fun xs _ =>
      30 * (Field.words k xs).length + 75 * xs.length + 20) := by
  have hone := writeField_meets (w := w) (k := k) ho hr
  sep_enter xs with hk hw ha hb
  sep_for fun i =>
    ⟨[a+i*3,Field.atPos b k xs i,2^k,xs.length,i],i ≤ xs.length,
      30 * Field.leftLen k xs i + 62 * (xs.length-i) + 6,
      [Assn.list (a+i*3) (Field.rows (xs.drop i)),
       Assn.list b (Field.words k (xs.take i)),
       Assn.free (Field.atPos b k xs i) (Field.leftLen k xs i)]⟩
  · have hnext := Field.atPos_succ b k xs hhi
    have hlen := Field.leftLen_succ k xs hhi
    have hlt := (Field.atPos_le b k xs (i+1)).trans_lt hb
    sep_apply Field.openRow a xs hhi
    sep_apply Field.openFree b k xs hhi
    sep_step from xs[i]
    sep_apply Field.closeRow b k xs hhi
    sep_run
  · simp only [Field.atPos,List.take_length]
    sep_run
  · simp [Field.atPos,Field.leftLen,Field.words]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))

end GraphicMI.Ram
