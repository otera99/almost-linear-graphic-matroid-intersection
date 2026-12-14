module

public import GraphicMI.Ram.EulerInput
public import GraphicMI.Ram.WiringProgram

/-! Procedure lists for the two phases surrounding the solver. The
Euler input builder shares its arc writers with the main reduction. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep CentroidRoots

variable {n m N w f : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    {p : Program}

namespace CentroidRoots.Wire

def code (f : ℕ) : List Stmt :=
  [prepare (f+1) (f+2),GateScan.labels,build (f+3) (f+4) (f+5),Prefix.scan,
    GateScan.pack,EntryScan.entries (f+6),EntryScan.find]

theorem placed (L : Side G T N) (hp : p.HasAt f (code f)) (hw : 1 < 2^w)
    (hl : 2*levels N < 2^w) (hs : cells n N < 2^w) (hm : m < 2^w) :
    Meets w p f ((fullSpec L w).withCost fun _ _ => fullCost n m N) := by
  apply prepare_meets L (labels := f+1) (make := f+2) hw hs hp.head
  · exact hp.get (i := 1) (by simp [code])
  apply build_meets L (indexP := f+3) (packP := f+4) (entryP := f+5) (findP := f+6) hw hl hs hm
  · exact hp.get (i := 2) (by simp [code])
  · exact hp.get (i := 3) (by simp [code])
  · exact hp.get (i := 4) (by simp [code])
  · exact hp.get (i := 5) (by simp [code])
  · exact hp.get (i := 6) (by simp [code])

end CentroidRoots.Wire

namespace Project

def code (f r : ℕ) : List Stmt :=
  [prepare (f+1) (f+2),forward (r+11) (r+8) (f+3),Std.copy,unpack]

theorem placed {r : ℕ} (L : Side G T N) (F : Finset (Fin m)) (load : L.scene.Arc → ℕ)
    (hp : p.HasAt f (code f r)) (hr : p.HasAt r (reductionCode r)) (hw : 15 < 2^w) :
    Meets w p f ((inputSpec L F load w).withCost fun _ _ => 220*len L+600) := by
  apply prepare_meets L F load (make := f+1) (cp := f+2) hw hp.head
  · apply forward_meets (side := r+11) (plain := r+8) (wr := r+9) (copyP := f+3) hw
    · exact hp.get (i := 1) (by simp [code])
    · apply sideArcs_meets (core := r+12) (wire := r+13) (plain := r+8)
        (scan := r+14) (one := r+15) (wr := r+9)
      · exact hr.get (i := 11) (by simp [reductionCode])
      · exact hr.get (i := 12) (by simp [reductionCode])
      · exact hr.get (i := 13) (by simp [reductionCode])
      · exact hr.get (i := 8) (by simp [reductionCode])
      · exact hr.get (i := 14) (by simp [reductionCode])
      · exact hr.get (i := 15) (by simp [reductionCode])
      · exact hr.get (i := 9) (by simp [reductionCode])
    · exact hr.get (i := 8) (by simp [reductionCode])
    · exact hr.get (i := 9) (by simp [reductionCode])
    · exact hp.get (i := 3) (by simp [code])
  · exact hp.get (i := 2) (by simp [code])

end Project
end GraphicMI.Ram
