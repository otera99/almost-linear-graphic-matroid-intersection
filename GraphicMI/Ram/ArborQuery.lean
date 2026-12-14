module

public import GraphicMI.Ram.ArborUnit
public import GraphicMI.Ram.PackPublish

/-! Contract common to all three ranges of the packing budget. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling LGraph ColorPublisher
open scoped ENNReal

variable {m n k : ℕ} (G : LGraph (Fin n) (Fin m)) (p : Program) (f w N b R : ℕ)

def queryTime (m T : ℕ) := T+5000*(m+1)

noncomputable def beforeQuery (G : LGraph (Fin n) (Fin m)) (x : PackTrial.Addr)
    (u w : ℕ) :=
  PackTrial.before G (fun _ => 1) x w * Assn.list u (flags (graph G))

noncomputable def afterQuery (G : LGraph (Fin n) (Fin m)) (x : PackTrial.Addr)
    (u w : ℕ) (Z : Option (G.Packed k)) (last : ℕ) :=
  PackTrial.input G (fun _ => 1) x * Assn.list u (flags (graph G)) *
    (x.base ↦ Child.status Z) * Assn.list (x.base+1) (field (PackTrial.assign Z)) *
    Fresh.Driver.tail w last

def Query (k : ℕ) (Q : Attempt (G.Packed k)) (bill : Sampling.Cost) (T : ℕ) : Prop :=
  ∀ {j u q : ℕ} {x : PackTrial.Addr} {σ : Bits} {Z : Option (G.Packed k)},
    j+2 ≤ (N+2)^1 → x.base ≤ frontier N R j → u+m < 2^w →
    Q.read σ = some (q,Z) →
    Fresh.Driver.Call w p f (x.args m N b 1 k ++ [u]) σ q
      (bill σ + (queryTime m T:ℝ≥0∞)) (beforeQuery G x u w)
      (fun last => x.base+m+1 ≤ last ∧ last < 2^w ∧ last ≤ frontier N R (j+2))
      (afterQuery G x u w Z)

end GraphicMI.Ram.ArborTrial
