module

public import GraphicMI.CentroidScaled

/-! Arbitrary node and arc permutations supplied to a table solver. -/

@[expose] public section

namespace GraphicMI.Ram

open LGraph

structure CodeOrder (V A : Type*) where
  n : ℕ
  m : ℕ
  nodes : V ≃ Fin n
  arcs : A ≃ Fin m

variable {V W E : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {X Y : Finset E} {N : ℕ}

abbrev PairOrder (L : Scene G X N) (R : Scene H Y N) :=
  CodeOrder (Gates.Node E ↥X L.shape.Gate ⊕ Gates.Node E ↥Y R.shape.Gate)
    (Coupling.Arc E L.Arc R.Arc)

abbrev SplitOrder (L : Scene G X N) (R : Scene H Y N) :=
  CodeOrder ((E ⊕ Unit) ⊕ Gates.Node E ↥X L.shape.Gate ⊕ Gates.Node E ↥Y R.shape.Gate)
    (ScaledSplit.Arc E L.Arc R.Arc)

end GraphicMI.Ram
