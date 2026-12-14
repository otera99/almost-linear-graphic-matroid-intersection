module

public import GraphicMI.Ram.AdvancePad
public import GraphicMI.Ram.ForestRoundSpace
import Mathlib.Tactic.Linarith

/-! Advance over both centroid matrices and their private workspaces. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Project

variable {n r m N d j base : ℕ}

theorem advance_next (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hm : m ≤ N)
    (hd : 19 ≤ d) (hb : base ≤ frontier N d j) :
    next n r m N base ≤ frontier N d (j+1) := by
  apply advance_small _ hd hb
  have ha : cells n N ≤ (2*N+1)*(2*N) := Nat.mul_le_mul (level_limit N) (by omega)
  have hb' : cells r N ≤ (2*N+1)*(2*N) := Nat.mul_le_mul (level_limit N) (by omega)
  rw [layout]
  nlinarith

end GraphicMI.Ram.ForestRound
