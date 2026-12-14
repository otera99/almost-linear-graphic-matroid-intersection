module

public import GraphicMI.Ram.LoopCost
public import GraphicMI.Ram.ForestTick

/-! The concrete RAM transition at any one round. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM WordRAM.Sep CentroidRoots FlowDriver Reduction Project LGraph

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  (X : Source G N) (Y : Source H N) (C : CostBuffer m)
  (k l : ℕ) (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m))

def pairStep (p Q : Program) (go w c D pos time : ℕ) : Prop :=
  ∃ (ht : G.SpanningForest (T pos)) (hu : H.SpanningForest (U pos)) (xs : List ℕ),
    let L := X.stage ht
    let M := Y.stage hu
    Bill Q c D N m time (pairData L M C k l 0 0) xs ∧
    Meets w p go ((tickPairSpec X Y ht hu C k l draws pos div (T (pos+1)) (U (pos+1))
      w c xs).withCost fun _ _ => charge n r m N time + 200)

def splitStep (X : Source G N) (C E : CostBuffer m) (k l : ℕ)
    (draws : List ℕ) (div : ℕ) (T U : ℕ → Finset (Fin m)) (p Q : Program) (go w c D pos time : ℕ) : Prop :=
  ∃ (ht : G.SpanningForest (T pos)) (hu : G.SpanningForest (U pos)) (xs : List ℕ),
    let L := X.stage ht
    let M := X.stage hu
    Bill Q c D N m time (splitData L M C E k l 0 0) xs ∧
    Meets w p go ((tickSplitSpec X ht hu C E k l draws pos div (T (pos+1)) (U (pos+1))
      w c xs).withCost fun _ _ => charge n n m N time + 200)

end GraphicMI.Ram.ForestRound
