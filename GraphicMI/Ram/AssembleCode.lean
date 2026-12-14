module

public import GraphicMI.Ram.AssemblePair
public import GraphicMI.Ram.AssembleSplit
public import GraphicMI.Ram.RoundBlocks

/-! Link the wiring and both solver calls. The host may prepend other
procedures, including the closed-flow input builder. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow

theorem head_at {f : ℕ} {p : Program} {l m : List Stmt} (hp : p.HasAt f (l ++ m)) :
    p.HasAt f l := by
  intro i hi
  have ht := hp.get (i := i) (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at ht

namespace Reduction

def assembly (Q : Program) (c f : ℕ) :=
  [assemblePair (f+2) (f+9),assembleSplit (f+2) (f+10)] ++
    (Wire.code (f+2) ++ code Q c (f+9))

variable {p Q : Program} {c f N n m r w : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {T U : Finset (Fin m)}

theorem blocks (hp : p.HasAt f (assembly Q c f)) :
    p.HasAt (f+2) (Wire.code (f+2)) ∧ p.HasAt (f+9) (code Q c (f+9)) := by
  have h : p.HasAt (f+2) (Wire.code (f+2) ++ code Q c (f+9)) := tail_at hp
  exact ⟨head_at h,tail_at h⟩

structure Room (N m w : ℕ) : Prop where
  wide : 15 < 2^w
  small : m < 2^w
  depth : 2*levels N < 2^w
  table : cells (2*m) N < 2^w

theorem Room.wire (hw : Room N m w) (hp : p.HasAt f (assembly Q c f)) (hn : n ≤ 2*m)
    (L : Side G T N) :
    Meets w p (f+2) ((Wire.fullSpec L w).withCost fun _ _ => Wire.fullCost n m N) :=
  Wire.placed L (blocks hp).1 (by have := hw.wide; omega) hw.depth
    ((Nat.mul_le_mul_left (levels N) hn).trans_lt hw.table) hw.small

theorem pair_assembled (L : Side G T N) (R : Side H U N) (C : CostBuffer m) (k l : ℕ)
    {t : ℕ} {xs : List ℕ} (hp : p.HasAt f (assembly Q c f))
    (hw : Room N m w) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hs : ∀ x y, Meets w p (f+9) ((pairSpec w c
      (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N)))
      C k l N xs).withCost fun _ _ => t)) :
    Meets w p f ((assembledPairSpec L R C k l w c xs).withCost fun _ _ =>
      Wire.fullCost n m N + Wire.fullCost r m N + t + 240) :=
  assemblePair_meets L R C k l hw.wide hp.head (hw.wire hp hn L) (hw.wire hp hr R) hs

theorem split_assembled (L : Side G T N) (R : Side G U N) (C D : CostBuffer m) (k l : ℕ)
    {t : ℕ} {xs : List ℕ} (hp : p.HasAt f (assembly Q c f))
    (hw : Room N m w) (hn : n ≤ 2*m)
    (hs : ∀ x y, Meets w p (f+10) ((splitSpec w c
      (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells n N)))
      C D k l N xs).withCost fun _ _ => t)) :
    Meets w p (f+1) ((assembledSplitSpec L R C D k l w c xs).withCost fun _ _ =>
      Wire.fullCost n m N + Wire.fullCost n m N + t + 240) :=
  assembleSplit_meets L R C D k l (solve := f+10) hw.wide
    (hp.get (i := 1) (by simp [assembly])) (hw.wire hp hn L) (hw.wire hp hn R) hs

end Reduction
end GraphicMI.Ram
