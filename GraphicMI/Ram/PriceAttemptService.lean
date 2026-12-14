module

public import GraphicMI.Ram.PriceAttempt
public import GraphicMI.Ram.PriceAttemptBudget
import Mathlib.Tactic.Linarith

/-! One last ordinary round, including allocation, hierarchy construction,
both solves, recovery of the prices and checking the selected labels. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

variable {p Q Q' : Program} {n r m N c D B t c' D' s W f d j k : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
    (ht : G.SpanningForest T) (hu : H.SpanningForest U)
    {a w : Fin m → ℤ} {cert : Certified (Fin m)}

theorem workspace (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hm : m ≤ N)
    (hd : 19 ≤ d) {base : ℕ} (hb : base ≤ frontier N d j) :
    base + verifySpace n r m ≤ frontier N d (j+1) := by
  apply Project.advance_small _ hd hb
  unfold verifySpace PriceAccept.space
  nlinarith

variable (h : Final (X.stage ht) (Y.stage hu) a w Q Q' c D c' D' B cert t s)
    (hd : 19 ≤ d) (hD : D ≤ d) (hD' : D' ≤ d)
    (hw : (k+d+1)*Ram.bits N ≤ W) (hj : j+8 ≤ (N+2)^k)
    (hB : B ≤ N^d) (hlo : (scale d+1)*Ram.bits N ≤ W)
    (hhi : W ≤ Ram.bits N / 4000 * Ram.bits N)

include h hd hD hD' hw hj in
theorem Final.layout (q : ℕ × ℕ) :
    Layout (pairData (X.stage ht) (Y.stage hu) (negCosts w q) 1 1 0 0)
      (finalInstance (X.stage ht) (Y.stage hu) a w Q c D) c c' n r m N W d j := by
  have hm : m ≤ N := by simpa using X.size
  intro base hb
  have hb₁ : base+1 ≤ frontier N d (j+1) :=
    (Nat.le_add_right _ _).trans (advance hb (Nat.zero_le _))
  have hb₂ := ForestRound.advance_next X.compact Y.compact hm hd hb₁
  have hb₃ := Project.advance_pad hm hd hb₂
  obtain ⟨ha,ha',hb₅⟩ := h.addresses q hD hD' hw (by omega) hb₃
  have hb₆ := workspace X.compact Y.compact hm hd hb₅
  have hlim := room_encoded hw (by omega) hb₆ (Nat.zero_le _) (Nat.two_pow_pos 0)
  refine ⟨ha,ha',?_,hb₆⟩
  unfold scratch
  omega

include h hD hD' hB hlo hhi in
theorem Final.forest (hp : p.HasAt f (forestCode Q Q' c c' f)) (q z : ℕ × ℕ) :
    Meets W p f ((forestSpec X Y ht hu (negCosts w q) a z B
      (finalInstance (X.stage ht) (Y.stage hu) a w Q c D) c c' W
      (SplitCheck.payload (Equiv.refl _) B cert)).withCost fun _ _ =>
        3*t+801*s+HierarchyRAM.cost n m N+HierarchyRAM.cost r m N+200) := by
  let go := f+1+(HierarchyRAM.code (f+1)).length
  have hx : p.HasAt (f+1) (HierarchyRAM.code (f+1) ++ allocCode Q Q' c c' go) := tail_at hp
  have hm : m ≤ N := by simpa using X.size
  exact forest_meets X Y ht hu _ a z B (hier := f+1) (go := go) hp.head
    (ForestRound.build X ht (head_at hx) hlo) (ForestRound.build Y hu (head_at hx) hlo)
    (h.placed (tail_at hx) hm X.compact Y.compact hD hD' hB hlo hhi q z)

include h hd hD hD' hw hj hB hlo hhi in
theorem Final.attempt (hp : p.HasAt f (attemptCode Q Q' c c' f)) (q z : ℕ × ℕ) :
    Meets W p f ((attemptSpec X Y ht hu (negCosts w q) a z B cert W d j).withCost
      fun _ _ => 5*t+801*s) := by
  have hx : p.HasAt (f+1) (PriceAccept.code (f+1) ++ forestCode Q Q' c c' (f+9)) := tail_at hp
  have hm : m ≤ N := by simpa using X.size
  have hwide := (Project.room hm hlo).1.wide
  have hbits := enough_bits hwide hhi
  have hgo := h.forest X Y ht hu hD hD' hB hlo hhi (tail_at hx) q z
  have hboth := PriceAccept.meets G H B cert (head_at hx) (W := W) (by omega)
  have hl := h.layout X Y ht hu hd hD hD' hw hj q
  refine (attempt_meets X Y ht hu _ a z B cert (go := f+9) (both := f+1)
    hp.head hgo hboth hl).withCost_mono ?_
  intro _ _
  have bill := ForestRound.bill_pair q h.2.1
  have hcost := bill.cost X.compact Y.compact hbits
  have hcheck := PriceAccept.budget_le bill X.compact Y.compact hm hbits
  unfold ForestRound.charge at hcost
  omega

end GraphicMI.Ram.PriceLink
