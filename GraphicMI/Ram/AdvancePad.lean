module

public import GraphicMI.Ram.RoundSpace
import Mathlib.Tactic.Linarith

/-! A polynomial slot covers all six fixed buffers, independently of
the number of occupied gates. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open CentroidRoots

variable {m N d j base x : ℕ}

theorem advance_small (hx : x ≤ base+16384*(N+2)^2)
    (hd : 19 ≤ d) (hb : base ≤ frontier N d j) :
    x ≤ frontier N d (j+1) := by
  have h : 16384*(N+2)^2 ≤ 2^(d*Ram.bits N) := by
    calc
      _ ≤ (N+2)^14 * (N+2)^2 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 14)
      _ = (N+2)^(14+2) := (pow_add _ _ _).symm
      _ ≤ (N+2)^d := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := below N d
  rw [frontier,Nat.succ_mul]
  unfold frontier at hb
  omega

theorem level_limit (N : ℕ) : levels N ≤ 2*N+1 := by
  have : Nat.clog 2 (2*N) ≤ 2*N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold levels
  omega

theorem advance_pad (hm : m ≤ N) (hd : 19 ≤ d) (hb : base ≤ frontier N d j) :
    finish base (pad m N) ≤ frontier N d (j+1) := by
  refine advance_small ?_ hd hb
  have h := Nat.mul_le_mul (level_limit N) hm
  unfold finish pad
  nlinarith

end GraphicMI.Ram.Project
