module

public import GraphicMI.Ram.PriceAcceptBoth
public import GraphicMI.Ram.ForestBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both bitmap checks fit into the charge for the perturbed pair call. -/

@[expose] public section

namespace GraphicMI.Ram.PriceAccept
open WordRAM WordRAM.Std CentroidRoots MinCostFlow FlowDriver ForestRound

variable {Q : Program} {n r m N c D t : ℕ} {I : Instance} {xs out : List ℕ}

theorem side_le (hn : n ≤ 2*m) (hm : m ≤ N) :
    cost n m ≤ 900 * Ram.bits N * (m+1) := by
  have hlog : Nat.log 2 n ≤ Ram.bits N := by
    have h : N+2 < 2^Ram.bits N := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hl : n < 2^(Ram.bits N+1) := by rw [pow_succ]; omega
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hz hl)
  have hb : 1 ≤ Ram.bits N := Nat.succ_pos _
  unfold cost scanCost ufFindCost
  nlinarith [Nat.mul_le_mul_left m hlog,Nat.mul_le_mul_left m hb]

theorem budget_le (h : Bill Q c D N m t I xs) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hm : m ≤ N) (hw : 4000 ≤ Ram.bits N) :
    budget n r m + 1000 ≤ t := by
  have hh := h.size
  obtain ⟨u,_,rfl,hu⟩ := h.hosted
  obtain ⟨_,_,_,ht⟩ := hu.2.2.1
  have hv : reserve I N ≤ u := (Nat.le_add_left _ _).trans ht
  calc
    _ ≤ 4000 * Ram.bits N * (m+1) := by
      unfold budget
      nlinarith [side_le hn hm,side_le hr hm]
    _ ≤ Ram.bits N * Ram.bits N * localSize I :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) hh
    _ = reserve I N := by unfold reserve; ring
    _ ≤ _ := hv.trans (Nat.le_mul_of_pos_left _ (by decide))

end GraphicMI.Ram.PriceAccept
