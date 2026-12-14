module

public import GraphicMI.Ram.PackLayout
public import GraphicMI.SamplingOverhead
public import GraphicMI.Ram.NodeBudget
import Mathlib.Tactic.Ring

/-! Group the child arenas of an entire packing trial into one
larger slot. A restart can then reuse the standard clearing routine. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup Sampling LGraph
open scoped ENNReal

def inner (N j : ℕ) := j*2^(2*Ram.bits N)

theorem zoom (N D j : ℕ) :
    frontier N (D+2) j = frontier N D (inner N j) := by
  unfold frontier inner
  rw [Nat.add_mul,pow_add]
  ring

theorem zoom_le {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ (N+2)^1) :
    inner N j ≤ (N+2)^4 := by
  have hb : 2^Ram.bits N ≤ (N+2)*2 := by
    unfold Ram.bits
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  rw [inner,mul_comm 2,pow_mul]
  refine (Nat.mul_le_mul hj (Nat.pow_le_pow_left hb 2)).trans ?_
  calc
    _ = (N+2)^3*4 := by ring
    _ ≤ (N+2)^3*(N+2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

theorem zoom_step (N j : ℕ) :
    inner N j + (N+2)^2 ≤ inner N (j+1) := by
  rw [inner,inner,Nat.succ_mul j (2^(2*Ram.bits N))]
  exact Nat.add_le_add_left (below N 2) _

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ)
  (p : Program) (f w N b A R k : ℕ)

def Trial (Rnd : Attempt (G.Packed k)) (bill : Sampling.Cost) (t : ℕ) :=
  ∀ {j : ℕ} {x : Addr} {st : State} {hf : Heap} {args : List Expr} {q : ℕ}
      {ω : Bits} {result : Option (G.Packed k)} (reg : ℕ),
    j+1 ≤ (N+2)^1 → x.base ≤ frontier N R j →
    WordsOk w st → evalArgs w st args = some (x.args m N b A k) →
    Owned w hf (before G a x w) st →
    Rnd.read (skipBits st.pos ω) = some (q,result) →
    ∃ z u last, Runs w p ω (.call reg f args) st .normal z u ∧
      (u : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + ((t+argsSize args : ℕ) : ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs reg last ∧
      x.base < last ∧ last < 2^w ∧ last ≤ frontier N R (j+1) ∧
      Owned w hf (after G a x w k result last) z

def Available (ℓ : ℕ) (δ : ℝ) :=
  ∃ (Rnd : Attempt (G.Packed k)) (bill : Sampling.Cost) (t n : ℕ),
    n ≤ envelope N (scaledRounds N (b+1) A) ∧
    Estimate Rnd (Packed.Optimal a) bill n (N^b) ∧
    Real.log ((N : ℝ)+2)^ℓ * ((t+50*n : ℕ) : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
    Trial G a p f w N (b+1) A R k Rnd bill t

end GraphicMI.Ram.PackTrial
