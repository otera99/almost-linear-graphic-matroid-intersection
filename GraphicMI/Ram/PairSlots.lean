module

public import GraphicMI.Ram.PairEntry
import Mathlib.Tactic.Linarith

/-! Allocate both recursive trees in the same restart slot. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM Fresh.Driver ScaledTrial
open PackTrial (inner)

variable {m N b A d w k l j D c ℓ base : ℕ} {Q : Program} {δ : ℝ}

theorem slots (C : Machine N b A)
    (hB : C.B = Node.stride N b A) (hkl : k+l ≤ N)
    (hs : 8*(Node.stride N b A+1) ≤ N) :
    inner N j + 1 + PackingRoot.slots C k l ≤ inner N (j+1) := by
  refine le_trans ?_ (PackTrial.zoom_step N j)
  unfold PackingRoot.slots Machine.fuel
  rw [hB]
  have ht := Nat.mul_le_mul (show k-1+(l-1) ≤ N by omega)
    (show Node.stride N b A+1 ≤ N by omega)
  rw [Nat.add_mul] at ht
  nlinarith

theorem room (h : PackingBudget.Ready Q c D N b d ℓ w δ)
    (hj : j+1 ≤ (N+2)^1) (hbase : base ≤ frontier N (ForestRound.exponent D+2) j)
    (hm : m ≤ N) (hk : k+l ≤ N) :
    inner N (j+1) ≤ (N+2)^4 ∧
    start m k l base ≤ frontier N (ForestRound.exponent D) (inner N j+1) ∧
    start m k l base < 2^w ∧ frontier N (ForestRound.exponent D+2) (j+1) < 2^w := by
  have hN := h.localRun.allow.1
  have hJ := PackTrial.zoom_le hN hj
  have hsmall : 4*m+2*(k+l)+7 ≤ 2^(ForestRound.exponent D * Ram.bits N) := by
    refine le_trans ?_ (below N _)
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N+2)
      (by unfold ForestRound.exponent; omega : 3 ≤ ForestRound.exponent D))
    nlinarith [Nat.zero_le (N^3)]
  rw [PackTrial.zoom] at hbase ⊢
  have hs : start m k l base ≤ frontier N (ForestRound.exponent D) (inner N j+1) := by
    unfold start env dst ans
    rw [frontier,Nat.succ_mul (inner N j)]
    unfold frontier at hbase
    omega
  have he : inner N j+1 ≤ inner N (j+1) := (Nat.add_le_add_left
    (Nat.one_le_pow 2 (N+2) (by omega)) _).trans (PackTrial.zoom_step N j)
  exact ⟨hJ,hs,hs.trans_lt (Node.capacity h.localRun (he.trans hJ)),Node.capacity h.localRun hJ⟩

end GraphicMI.Ram.PairEntry
