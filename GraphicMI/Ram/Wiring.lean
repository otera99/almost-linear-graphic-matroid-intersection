module

public import GraphicMI.Ram.WriteLink

/-!
# Dense connector tables for the gate layout

The indices start at zero. An absent entry or parent has no target.
-/

@[expose] public section

namespace GraphicMI.Ram

structure Wiring (m o g : ℕ) where
  entry : Fin m → Bool → Option ℕ
  exit : Fin g → ℕ
  up : Fin g → Option ℕ
  entry_lt : ∀ i b j, entry i b = some j → j < g
  exit_lt : ∀ i, exit i < o
  up_lt : ∀ i j, up i = some j → j < g

end GraphicMI.Ram
