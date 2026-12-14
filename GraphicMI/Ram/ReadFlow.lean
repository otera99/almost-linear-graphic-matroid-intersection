module

public import GraphicMI.Ram.ReadNat
public import GraphicMI.Ram.WriteInt
import Mathlib.Tactic.Linarith

/-! Scan a solver output from left to right and store one word per arc.
Every flow used by this reduction is nonnegative. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

wram_def readFlow (rd : ℕ) (pos, base, m, dst) {
  x := 0
  for i in 0 .. m {
    x := rd(pos, base)
    mem[dst+i] := x
    pos := pos + 2 + mem[pos+1]
  }
  return pos
}

def flowWords (k : ℕ) (xs : List ℕ) := xs.flatMap fun x : ℕ => encodeInt k (x : ℤ)

def flowPtr (a k : ℕ) (xs : List ℕ) (i : ℕ) :=
  a + (flowWords k (xs.take i)).length

@[simp] theorem flowPtr_zero (a k : ℕ) (xs : List ℕ) : flowPtr a k xs 0 = a := by
  simp [flowPtr,flowWords]

@[simp] theorem flowPtr_end (a k : ℕ) (xs : List ℕ) :
    flowPtr a k xs xs.length = a + (flowWords k xs).length := by simp [flowPtr]

theorem flowPtr_succ (a k : ℕ) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    flowPtr a k xs (i+1) = flowPtr a k xs i + 2 + (Nat.digits (2^k) xs[i]).length := by
  simp only [flowPtr,flowWords,List.take_add_one,List.getElem?_eq_getElem hi,Option.toList_some,
    List.flatMap_append,List.flatMap_singleton,List.length_append,(output_digits k xs[i]).1,
    List.length_cons]
  omega

theorem flowPtr_le (a k : ℕ) (xs : List ℕ) (i : ℕ) :
    flowPtr a k xs i ≤ a + (flowWords k xs).length := by
  have h : flowWords k xs = flowWords k (xs.take i) ++ flowWords k (xs.drop i) := by
    rw [flowWords,flowWords,flowWords,← List.flatMap_append,List.take_append_drop]
  rw [flowPtr,h,List.length_append]
  omega

theorem remaining_split (a k : ℕ) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    Assn.list (flowPtr a k xs i) (flowWords k (xs.drop i)) =
      (flowPtr a k xs i ↦ 0) *
      (flowPtr a k xs i + 1 ↦ (Nat.digits (2^k) xs[i]).length) *
      Assn.list (flowPtr a k xs i + 2) (Nat.digits (2^k) xs[i]) *
      Assn.list (flowPtr a k xs (i+1)) (flowWords k (xs.drop (i+1))) := by
  rw [List.drop_eq_getElem_cons hi,flowWords,List.flatMap_cons,Assn.list_append,
    (output_digits k xs[i]).1,List.length_cons,List.length_cons,flowPtr_succ a k xs hi]
  rw [show flowPtr a k xs i + ((Nat.digits (2^k) xs[i]).length + 1 + 1) =
        flowPtr a k xs i + 2 + (Nat.digits (2^k) xs[i]).length by omega]
  simp only [Assn.list_cons,flowWords,mul_assoc]

def readFlowSpec (w k d : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs,ys) args => ⨆ (a : ℕ) (dst : ℕ),
    ⌜args = [a,2^k,xs.length,dst] ∧ ys.length = xs.length ∧ 1 ≤ k ∧
      2 < 2^w ∧ a + (flowWords k xs).length < 2^w ∧
      (∀ x ∈ xs, x < 2^w ∧ (Nat.digits (2^k) x).length ≤ d)⌝ *
      Assn.list a (flowWords k xs) * Assn.list dst ys
  post := fun (xs,_) args r => ⨆ (a : ℕ) (dst : ℕ),
    ⌜args = [a,2^k,xs.length,dst] ∧ r = a + (flowWords k xs).length⌝ *
    Assn.list dst xs

theorem readFlow_meets {w k d f rd : ℕ} {p : Program}
    (hp : p.procs[f]? = some (readFlow rd)) (hr : p.procs[rd]? = some readNat) :
    Meets w p f ((readFlowSpec w k d).withCost fun t _ =>
      (30 * d + 75) * t.1.length + 20) := by
  have hrd := readNat_meets (w := w) hr
  sep_enter ⟨xs,ys⟩ with hlen hk hw hfit hxs
  sep_step
  sep_for (fun i (x : ℕ) =>
    ⟨[flowPtr a k xs i,2^k,xs.length,dst,x,i],i ≤ xs.length,
      (30*d+62)*(xs.length-i)+6, [Assn.list (flowPtr a k xs i) (flowWords k (xs.drop i)),
      Assn.list dst (xs.take i ++ ys.drop i)]⟩) with x
  · have hb : 1 < 2^k := lt_of_le_of_lt hk Nat.lt_two_pow_self
    obtain ⟨hval,hd⟩ := hxs _ (List.getElem_mem hhi)
    have hrec := (output_digits k xs[i]).2
    have hpos := flowPtr_succ a k xs hhi
    have hlt := (flowPtr_le a k xs (i+1)).trans_lt hfit
    sep_apply remaining_split a k xs hhi
    sep_step from (2^k, Nat.digits (2^k) xs[i])
    sep_run
    exact set_take_append_drop hhi hlen.ge (by omega)
  · sep_run
  · simp only [flowPtr_zero,List.drop_zero]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by simp only [Nat.sub_zero]; push_cast; nlinarith))

end GraphicMI.Ram
