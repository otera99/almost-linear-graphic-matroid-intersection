module

public import GraphicMI.Ram.ArborStage
public import GraphicMI.Ram.ArborBoot

/-! Input/output contract for the adaptive search body. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor

variable {m n : ℕ} (G : LGraph (Fin n) (Fin m)) (p : Program) (f w N b R : ℕ)
  (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost) (T : ℕ)

def Loop : Prop :=
  ∀ {j : ℕ} {a : Slots} {x : PackTrial.Addr} {σ : Bits}
    {q : ℕ} {Z : Option (Boundary G)},
    Bounds m n w a → j+2*(Nat.clog 2 m+2) ≤ (N+2)^1 → x.base ≤ frontier N R j →
    (go Q (Nat.clog 2 m) 0 m).read σ = some (q,Z) →
    Call w p f (vs x a m N b (vertices G) 0 m) σ q
      (fare Q bill (Nat.clog 2 m) 0 m σ + duration m T (Nat.clog 2 m))
      (startAt G x a w) (fits w N R x.base (j+2*(Nat.clog 2 m+2)))
      (ArborTrial.endAt G x a w Z)

end GraphicMI.Ram.ArborTrial
