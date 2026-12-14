module

public import GraphicMI.Ram.ProjectBoth
public import GraphicMI.Ram.AssembledTrial

/-! A single procedure list for the network solver and the updates.
The same copy of the arc writers is called during both phases. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots

def block (Q : Program) (c f : ℕ) : List Stmt :=
  [both (f+1),advance (f+2) (f+6)] ++
    (code (f+2) (f+30) ++ (ScaledExchange.block (f+6) ++ Reduction.assembly Q c (f+19)))

variable {n r m N f w c : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} {p Q : Program}
  (hp : p.HasAt f (block Q c f))

include hp

theorem linked :
    p.HasAt (f+2) (code (f+2) (f+30)) ∧
    p.HasAt (f+6) (ScaledExchange.block (f+6)) ∧
    p.HasAt (f+19) (Reduction.assembly Q c (f+19)) := by
  have h : p.HasAt (f+2) (code (f+2) (f+30) ++
      (ScaledExchange.block (f+6) ++ Reduction.assembly Q c (f+19))) := tail_at hp
  exact ⟨head_at h,head_at (tail_at h),tail_at (tail_at h)⟩

variable {L : Side G T N} {R : Side H U N} {k l i b flag : ℕ}
    {S P A B : Finset (Fin m)} {left : L.scene.Arc → ℕ} {right : R.scene.Arc → ℕ}
    {ys zs xs : List ℕ}

theorem side (hw : 15 < 2^w) (hs : sideSize m L.o L.g < 2^w)
    (hx : Meets w p (f+6) (L.call A left k i w S ys)) :
    Meets w p (f+1) ((spec L A left k i S w).withCost fun _ _ => time m L.o L.g k) := by
  obtain ⟨h,_,hr⟩ := linked hp
  have ha := (Reduction.linked (Reduction.blocks hr).2).1
  exact advance_meets L A left k i S (make := f+2) (move := f+6)
    (hp.get (i := 1) (by simp [block])) (placed L A left h ha hw) hx hw hs

def total (m o g h q k l : ℕ) := time m o g k + time m h q l + 180

theorem updates (hw : 15 < 2^w) (hs : sideSize m L.o L.g < 2^w)
    (hr : sideSize m R.o R.g < 2^w)
    (ha : Meets w p (f+6) (L.call A left k i w S ys))
    (hb : Meets w p (f+6) (R.call B right l b w P zs))
    (h : supplied L R xs left right A B flag) :
    Meets w p f ((bothSpec L R xs k l i b flag S P w).withCost fun _ _ =>
      total m L.o L.g R.o R.g k l) :=
  both_meets L R xs k l i b flag S P (step := f+1)
    hp.head (side hp hw hs ha) (side hp hw hr hb) h

end GraphicMI.Ram.Project
