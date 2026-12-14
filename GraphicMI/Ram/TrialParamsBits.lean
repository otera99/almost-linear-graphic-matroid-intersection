module

public import GraphicMI.Ram.TrialParamsWidth
public import WordRAM.Std.Bits

/-! Integer power, ceiling logarithm and round counts as callable word operations. -/

@[expose] public section
namespace GraphicMI.Ram.TrialParams

open WordRAM WordRAM.Sep WordRAM.Std

variable {N b A w i j u : ℕ} {p : Program}

wram_def power (x,e) {
  y := 1
  for j in 0 .. e {
    y := y*x
  }
  return y
}

def powerSpec (x e : ℕ) : Spec Unit where
  pre _ args := ⌜args = [x,e]⌝
  post _ args z := ⌜args = [x,e] ∧ z=x^e⌝

theorem power_meets (hp : p.procs[i]? = some power) (hN : 0 < N) (hb : N^b < 2^w) :
    Meets w p i ((powerSpec N b).withCost fun _ _ => 20*b+20) := by
  have h1 := (Nat.pow_pos hN : 0 < N^b)
  sep_enter
  sep_step
  sep_for (fun j => ⟨[N,b,N^j,j],j ≤ b,6*(b-j)+5,[]⟩)
  · have he : N^j*N = N^(j+1) := (pow_succ _ _).symm
    have hl := (Nat.pow_le_pow_right hN hhi).trans_lt hb
    sep_run
    exact he.trans_lt hl
  · sep_run

def logSpec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ x < 2^w⌝
  post x args z := ⌜args = [x] ∧ z = Nat.clog 2 x⌝

theorem log_meets (hp : p.procs[i]? = some (clog2 j)) (hb : p.procs[j]? = some bitLength)
    (hw : 1 < 2^w) :
    Meets w p i ((logSpec w).withCost fun _ _ => 12*w+19) := by
  have hs := clog2_meets hp (bitLength_meets (w := w) hb)
  refine hs.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  sep_entail
  have hx : Nat.size (x-1) ≤ w := Nat.size_le.mpr (by omega)
  omega

wram_def rounds (lg : ℕ) (q,U,C) {
  r := lg(q*U*C)
  return C*r
}

def roundsSpec (N b A w : ℕ) : Spec ℕ where
  pre C args := ⌜args = [sizeArg N b,limit N b A,C] ∧
       sizeArg N b*limit N b A < 2^w ∧ sizeArg N b*limit N b A*C < 2^w ∧
       roundBudget N b C (limit N b A) < 2^w⌝
  post C args z := ⌜args = [sizeArg N b,limit N b A,C] ∧ z = roundBudget N b C (limit N b A)⌝

theorem rounds_meets (hp : p.procs[i]? = some (rounds j))
    (hg : Meets w p j ((logSpec w).withCost fun _ _ => 12*w+19))
    (N b A : ℕ) :
    Meets w p i ((roundsSpec N b A w).withCost fun _ _ => 12*w+50) := by
  sep_enter C
  have he : C * Nat.clog 2 (sizeArg N b * limit N b A * C) =
      roundBudget N b C (limit N b A) := rfl
  sep_run

end GraphicMI.Ram.TrialParams
