module

public import GraphicMI.Ram.CentroidMain
public import GraphicMI.Ram.RoundBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same allowance pays for computing the sparse centroid matrices.
No part of their contents is supplied by an oracle. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Reduction MinCostFlow FlowDriver

variable {Q p : Program} {n r m N w c D t f : ℕ} {I : Instance} {out : List ℕ}

theorem hierarchy_time (hh : Hosted Q c D N [] I out t) (hn : n ≤ 2*m)
    (hsize : m+1 ≤ localSize I) (hw : 4000 ≤ Ram.bits N) :
    HierarchyRAM.cost n m N ≤ 12*t := by
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have hr : reserve I N ≤ t := (Nat.le_add_left _ _).trans ht
  have h : 3800 * levels N ≤ 12 * (Ram.bits N)^2 := by
    nlinarith [depth_bound N,Nat.mul_le_mul_right (Ram.bits N) hw]
  calc
    _ ≤ 3800 * levels N * (m+1) := HierarchyRAM.cost_le hn
    _ ≤ 12 * Ram.bits N ^ 2 * localSize I := Nat.mul_le_mul h hsize
    _ = 12 * reserve I N := by unfold reserve; ring
    _ ≤ 12 * t := Nat.mul_le_mul_left 12 hr

def charge (n r m N time : ℕ) :=
  910*(time/1001)+200 + HierarchyRAM.cost n m N + HierarchyRAM.cost r m N + 200

theorem charge_le (hh : Hosted Q c D N [] I out t) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hsize : m+1 ≤ localSize I) (hw : 4000 ≤ Ram.bits N) :
    charge n r m N (1001*t) + 2000 ≤ 1001*t := by
  have hl := hierarchy_time hh hn hsize hw
  have hr' := hierarchy_time hh hr hsize hw
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have h := (Nat.le_add_left (reserve I N) _).trans ht
  have hs : 4000^2 ≤ t := (Nat.pow_le_pow_left hw 2).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < localSize I)).trans h)
  unfold charge
  omega

theorem build {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (X : Source G N) (ht : G.SpanningForest T)
    (hp : p.HasAt f (HierarchyRAM.code f)) (hlo : (scale D+1)*Ram.bits N ≤ w) :
    Meets w p f ((HierarchyRAM.spec X ht w).withCost fun _ _ => HierarchyRAM.cost n m N) := by
  have hN : m ≤ N := by simpa using X.size
  have hn := X.compact
  have hd : 100*((N+2)+2)^2 < 2^w := by
    have hp : (N+2) ≤ (N+2)^(D+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N+2) (by omega : 1 ≤ D+1)
    have h := (scale_bound N D).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (show 0 < Ram.bits N from Nat.succ_pos _)).trans_le hlo))
    exact lt_of_le_of_lt (by gcongr) h
  have hh : levels N ≤ 2*N+1 := by
    unfold levels
    have : Nat.clog 2 (2*N) ≤ 2*N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega
  have hn' : n ≤ 2*N := by omega
  have hs : cells n N ≤ (2*N+1)*(2*N) := Nat.mul_le_mul hh hn'
  have hv : 4*n*n ≤ 4*(2*N)*(2*N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') hn'
  exact HierarchyRAM.meets X ht hp (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

end GraphicMI.Ram.ForestRound
