module

public import GraphicMI.Ram.BuildSplit
public import WordRAM.Memory

/-! A single relocatable procedure table serves both kinds of reductions,
including the common subroutines. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep

def reductionCode (f : ℕ) : List Stmt :=
  [buildPair (f+2) (f+4), buildSplit (f+3) (f+4),
   pairArcs (f+6) (f+7), splitArcs (f+8) (f+6) (f+9) (f+10) (f+7),
   wrapFields (f+5), writeDemands, doubleArcs (f+11), lastArcs (f+10) (f+9),
   plainArcs (f+9), writeArc, labelArcs (f+9), sideArcs (f+12) (f+13),
   coreArcs (f+8), wireArcs (f+14), linkArcs (f+15), writeLink (f+9)]

namespace Reduction
variable {p : Program} {f w m o g h j : ℕ} (hp : p.HasAt f (reductionCode f))
include hp

theorem both :
    Meets w p (f+6) ((doubleSpec w m o g h j).withCost fun _ _ => 150*doubleLen m o g h j+740) := by
  apply doubleArcs_meets (side := f+11)
  · exact hp.get (i := 6) (by simp [reductionCode])
  intro m' o' g'
  apply sideArcs_meets (core := f+12) (wire := f+13) (plain := f+8)
    (scan := f+14) (one := f+15) (wr := f+9)
  · exact hp.get (i := 11) (by simp [reductionCode])
  · exact hp.get (i := 12) (by simp [reductionCode])
  · exact hp.get (i := 13) (by simp [reductionCode])
  · exact hp.get (i := 8) (by simp [reductionCode])
  · exact hp.get (i := 14) (by simp [reductionCode])
  · exact hp.get (i := 15) (by simp [reductionCode])
  · exact hp.get (i := 9) (by simp [reductionCode])

theorem paired :
    Meets w p f ((buildPairSpec w m o g h j).withCost fun _ _ => pairBuildTime m o g h j) := by
  apply buildPair_meets (arcs := f+2) (wrap := f+4) (dem := f+5)
  · exact hp.head
  · apply pairArcs_meets (both := f+6) (finish := f+7)
    · exact hp.get (i := 2) (by simp [reductionCode])
    · exact both hp
    apply lastArcs_meets (labels := f+10) (wr := f+9)
    · exact hp.get (i := 7) (by simp [reductionCode])
    · exact hp.get (i := 10) (by simp [reductionCode])
    · exact hp.get (i := 9) (by simp [reductionCode])
  · exact hp.get (i := 4) (by simp [reductionCode])
  · exact hp.get (i := 5) (by simp [reductionCode])

theorem split :
    Meets w p (f+1) ((buildSplitSpec w m o g h j).withCost fun _ _ => splitBuildTime m o g h j) := by
  apply buildSplit_meets (arcs := f+3) (wrap := f+4) (dem := f+5)
  · exact hp.get (i := 1) (by simp [reductionCode])
  · apply splitArcs_meets (plain := f+8) (both := f+6) (wr := f+9)
      (labels := f+10) (finish := f+7)
    · exact hp.get (i := 3) (by simp [reductionCode])
    · exact hp.get (i := 8) (by simp [reductionCode])
    · exact both hp
    · exact hp.get (i := 9) (by simp [reductionCode])
    · exact hp.get (i := 10) (by simp [reductionCode])
    · exact hp.get (i := 7) (by simp [reductionCode])
  · exact hp.get (i := 4) (by simp [reductionCode])
  · exact hp.get (i := 5) (by simp [reductionCode])

end Reduction
end GraphicMI.Ram
