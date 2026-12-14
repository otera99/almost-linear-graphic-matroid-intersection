module

public import GraphicMI.Ram.AssembleCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The solver allowance also pays for producing all the gate columns.
This uses the quadratic logarithmic reserve of each hosted call. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM CentroidRoots MinCostFlow FlowDriver

variable {Q : Program} {I : Instance} {out : List ℕ} {c D N n r m t w : ℕ}

theorem depth_bound (N : ℕ) : levels N ≤ 12 * Ram.bits N := by
  have hc := classBudget_lower N
  have hb := classBudget_upper N
  have hl := Nat.log_mono_right (b := 2) (Nat.le_add_right N 2)
  unfold levels Ram.bits
  omega

theorem enough_bits (hw : 15 < 2^w) (hl : w ≤ Ram.bits N / 4000 * Ram.bits N) :
    4000 ≤ Ram.bits N := by
  by_contra! h
  rw [Nat.div_eq_of_lt h,zero_mul] at hl
  simp [show w = 0 by omega] at hw

theorem wire_cost (hh : Hosted Q c D N [] I out t) (hn : n ≤ 2*m)
    (hsize : m+1 ≤ localSize I) (hw : 4000 ≤ Ram.bits N) :
    Wire.fullCost n m N ≤ 3*t := by
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have hr : reserve I N ≤ t := (Nat.le_add_left _ _).trans ht
  have h : 1000 * levels N ≤ 3 * (Ram.bits N)^2 := by
    nlinarith [depth_bound N,Nat.mul_le_mul_right (Ram.bits N) hw]
  calc
    _ ≤ 1000 * levels N * (m+1) := Wire.fullCost_le hn
    _ ≤ 3 * Ram.bits N ^ 2 * localSize I := Nat.mul_le_mul h hsize
    _ = 3 * reserve I N := by unfold reserve; ring
    _ ≤ 3 * t := Nat.mul_le_mul_left 3 hr

variable {o g u v k l : ℕ} {L : SideBuffer m o g} {R : SideBuffer m u v} {C E : CostBuffer m}

theorem assembly_pair_time (hh : Hosted Q c D N [] (pairInstance L R C k l N) out t)
    (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hw : 4000 ≤ Ram.bits N) :
    Wire.fullCost n m N + Wire.fullCost r m N +
      (pairBuildTime m o g u v + t + 50) + 240 ≤ 900*t := by
  have hs : m+1 ≤ localSize (pairInstance L R C k l N) := by
    simp only [localSize,pairInstance,circulationRows,sideSize]
    omega
  have h1 := wire_cost hh hn hs hw
  have h2 := wire_cost hh hr hs hw
  have h3 := size_le_time hh
  simp only [localSize,pairInstance,circulationRows,Instance.m,length_pairEdges] at h3
  unfold pairBuildTime pairNodes
  omega

theorem assembly_split_time (hh : Hosted Q c D N [] (splitInstance L R C E k l N) out t)
    (hn : n ≤ 2*m) (hw : 4000 ≤ Ram.bits N) :
    Wire.fullCost n m N + Wire.fullCost n m N +
      (splitBuildTime m o g u v + t + 50) + 240 ≤ 900*t := by
  have hs : m+1 ≤ localSize (splitInstance L R C E k l N) := by
    simp only [localSize,splitInstance,circulationRows]
    omega
  have h1 := wire_cost hh hn hs hw
  have h3 := size_le_time hh
  simp only [localSize,splitInstance,circulationRows,Instance.m,length_splitEdges] at h3
  unfold splitBuildTime splitNodes
  omega

end GraphicMI.Ram.Reduction
