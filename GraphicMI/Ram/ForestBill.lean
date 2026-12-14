module

public import GraphicMI.Ram.ForestCost
public import GraphicMI.Ram.ForestPlace
public import GraphicMI.Ram.RoundTicket

/-! The same bill controls the complete call, including private storage.
Three slots suffice per round. The first two account for host arrays
and the last contains the encoded instance and solver address space. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Project Reduction FlowDriver MinCostFlow

variable {Q : Program} {n r m N d j c D t w : ℕ} {I : Instance} {xs : List ℕ}
  (B : Bill Q c D N m t I xs) (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hm : m ≤ N)

include B hn hr

theorem Bill.cost (hw : 4000 ≤ Ram.bits N) : charge n r m N t + 2000 ≤ t := by
  obtain ⟨u,_,rfl,hu⟩ := B.hosted
  exact charge_le hu hn hr B.size hw

def start (n r m N base : ℕ) := finish (next n r m N base) (pad m N)

def stop (n r m N c : ℕ) (I : Instance) (base : ℕ) :=
  start n r m N base + I.encode.length + 1 + 2^wordSize c I.encode

include hm in
theorem Bill.place {R base : ℕ} (hd : 19 ≤ d) (hD : D ≤ d)
    (hw : (R+d+1)*Ram.bits N ≤ w)
    (hb : base ≤ frontier N d j) (hj : j+4 ≤ (N+2)^R) :
    start n r m N base + I.encode.length + 2^(wordSize c I.encode+1) + 2 ≤ 2^w ∧
      stop n r m N c I base ≤ frontier N d (j+3) := by
  obtain ⟨_,_,_,hu⟩ := B.hosted
  have h := advance_pad hm hd (advance_next hn hr hm hd hb)
  exact hu.place hD hw h hj

end GraphicMI.Ram.ForestRound
