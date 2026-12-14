module

public import GraphicMI.ScaledAlgorithm
public import GraphicMI.ScaledEulerUpdate

/-!
# Integer workspace for computing a trial's parameters

Even the arguments of the ceiling logarithms are computed exactly in one
word. The bit count depends only on N and the fixed exponents b and d.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialParams

def width (N b d : ℕ) := (2*b+d+20)*(Nat.log 2 N+1)
def sizeArg (N b : ℕ) := 2*N^(b+1)
def depth (N : ℕ) := 1+Nat.clog 2 (2*N)
def limit (N b A : ℕ) := profitBudget N (perturbRange N b) A

structure Fits (N b A k l w : ℕ) : Prop where
  small : 16 < 2^w
  exponent : b+1 < 2^w
  double : 2*N < 2^w
  dyadic : 2*depth N < 2^w
  classes : 2*classBudget N < 2^w
  size : sizeArg N b < 2^w
  range : perturbRange N b < 2^w
  profit : limit N b A < 2^w
  unscaled : sizeArg N b * limit N b A * classBudget N < 2^w
  scaled : sizeArg N b * limit N b A * (2*classBudget N) < 2^w
  rounds : trialRounds N b A < 2^w
  long : scaledRounds N b A < 2^w
  alphabet : scaledAlphabet k l N < 2^w

variable {x y i j B N b d k l A w : ℕ}

private theorem prod (hx : x ≤ B^i) (hy : y ≤ B^j) :
    x*y ≤ B^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem fits_round {K : ℕ} (hB : 2 ≤ B) (hK : K ≤ B^6)
    (hX : sizeArg N b * limit N b A ≤ B^(2*b+d+10))
    (hm : B^(2*b+d+17) < 2^w) :
    sizeArg N b * limit N b A * K < 2^w ∧
      roundBudget N b K (limit N b A) < 2^w := by
  let X := sizeArg N b * limit N b A
  have hB' : 0 < B := by omega
  have hj : K ≤ B^(2*b+d+10) := hK.trans (Nat.pow_le_pow_right hB' (by omega))
  have hc : Nat.clog 2 (X*K) ≤ X+K := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have hsum : X+K ≤ B^(2*b+d+10+1) := by
    rw [pow_succ']
    exact (Nat.add_le_add hX hj).trans ((two_mul _).symm.trans_le (Nat.mul_le_mul_right _ hB))
  constructor
  · exact (prod hX hK).trans_lt ((Nat.pow_le_pow_right hB' (by omega)).trans_lt hm)
  · change K * Nat.clog 2 (X*K) < _
    rw [show 2*b+d+17 = 6+(2*b+d+10+1) by omega] at hm
    exact (prod hK (hc.trans hsum)).trans_lt hm

theorem fits (hN : 2 ≤ N) (hA : A ≤ N^d) (hk : k ≤ N) (hl : l ≤ N)
    (hw : width N b d ≤ w) : Fits N b A k l w := by
  let t := Nat.log 2 N+1
  let B := 2^t
  have hn : N ≤ B := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hB := hN.trans hn
  have hn' : 0 < N := by omega
  have hB' : 1 < B := hB
  have power (j) (hj : j < 2*b+d+20) : B^j < 2^w := by
    apply (Nat.pow_lt_pow_right hB' hj).trans_le
    rw [show B = 2^t by rfl,←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) hw
  have htwo : 2 ≤ B^1 := by simpa using hB
  have hn₁ : N ≤ B^1 := by simpa using hn
  have hq : sizeArg N b ≤ B^(b+2) := by
    rw [show b+2 = 1+(b+1) by omega]
    exact prod htwo (Nat.pow_le_pow_left hn _)
  have hr : perturbRange N b ≤ B^(b+3) := by
    rw [show b+3 = 2+(b+1) by omega]
    exact (perturbRange_upper hn' b).le.trans
      (prod (show 4 ≤ B^2 from Nat.pow_le_pow_left hB 2) (Nat.pow_le_pow_left hn _))
  have hU : limit N b A ≤ B^(b+d+8) :=
    profit_power hB hn hr (hA.trans (Nat.pow_le_pow_left hn _))
  have hK : classBudget N ≤ B^5 := by
    have h₁ : 12 ≤ B^4 := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left hB _)
    have ht : t ≤ B^1 := by rw [pow_one]; exact Nat.lt_two_pow_self.le
    exact (classBudget_upper N).trans (prod h₁ ht)
  have hJ : 2*classBudget N ≤ B^6 := prod htwo hK
  have hX : sizeArg N b * limit N b A ≤ B^(2*b+d+10) := by
    rw [show 2*b+d+10 = b+2+(b+d+8) by omega]
    exact prod hq hU
  have hm := power (2*b+d+17) (by omega)
  obtain ⟨h₁,h₂⟩ := fits_round hB (hK.trans (Nat.pow_le_pow_right hB'.le (by decide))) hX hm
  obtain ⟨h₃,h₄⟩ := fits_round hB hJ hX hm
  have h₅ : scaledAlphabet k l N ≤ B^14 :=
    prod (prod (prod htwo (hk.trans hn₁)) hK) (prod (prod htwo (hl.trans hn₁)) hK)
  have h₆ := hJ.trans_lt (power _ (by omega))
  have hs : 16 < 2^w := (show 16 ≤ B^4 from Nat.pow_le_pow_left hB 4).trans_lt
    (power _ (by omega))
  have hb : b+1 < 2^w := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left hB _ |>.trans (power (b+1) (by omega)).le)
  exact ⟨hs,hb,(prod htwo hn₁).trans_lt (power _ (by omega)),
    (classBudget_lower N).trans_lt (by omega),h₆,hq.trans_lt (power _ (by omega)),
    hr.trans_lt (power _ (by omega)),hU.trans_lt (power _ (by omega)),h₁,h₃,h₂,h₄,
    h₅.trans_lt (power _ (by omega))⟩

end GraphicMI.Ram.TrialParams
