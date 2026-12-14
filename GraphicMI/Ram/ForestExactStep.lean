module

public import GraphicMI.Ram.ForestSteps

/-! Retain the exact flow array. In particular the final candidate
can be recovered using the same arc order as the solver call. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM CentroidRoots LGraph Reduction FlowDriver Project

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

variable {p Q : Program} {n r m N c D k l f w t pos div a b : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U S P : Finset (Fin m)} {draws : List ℕ}
    (X : Source G N) (Y : Source H N) (hp : p.HasAt f (steps Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)

include hp hlo hhi

theorem pair_at {u : Fin m → ℤ} (ht : G.SpanningForest T) (hu : H.SpanningForest U)
    (z : ℕ × ℕ)
    (hd : Meets w p (f+1) ((TrialDraw.indexSpec draws pos div a b).withCost fun _ _ => 36))
    (Hrun : PairRun Q c D k l (X.stage ht) (Y.stage hu) u t)
    (Hcall : let L := X.stage ht
             let R := Y.stage hu
             let Z := L.pair R
             let xs := values Z.order (Z.net k l u) Q c D N
             ∀ z, Calls Q c D N 0 t fun w =>
               roundPairSpec L R (negCosts u z) k l a b S P w c xs) :
    let L := X.stage ht
    let R := Y.stage hu
    let Z := L.pair R
    let xs := values Z.order (Z.net k l u) Q c D N
    Bill Q c D N m t (pairData L R (negCosts u z) k l 0 0) xs ∧
      Meets w p f ((tickPairSpec X Y ht hu (negCosts u z) k l draws pos div S P w c xs).withCost
        fun _ _ => charge n r m N t + 200) := by
  have B := bill_pair z Hrun
  have hs := pair_service X Y ht (at_service hp) hlo hhi hu (negCosts u z) B (Hcall z)
  exact ⟨B,tick_pair X Y ht hu _ k l (at_tick hp) hd hs⟩

theorem split_at {u : Fin m ⊕ Fin m → ℤ} (s : ScaledState G G) (z z₂ : ℕ × ℕ)
    (hd : Meets w p (f+1) ((TrialDraw.indexSpec draws pos div a b).withCost fun _ _ => 36))
    (Hrun : SplitRun Q c D k l s (X.stage s.1.property) (X.stage s.2.property) u t)
    (Hcall : let L := X.stage s.1.property
             let R := X.stage s.2.property
             let Z := L.split (s := s) R
             let xs := values Z.order (Z.net k l u) Q c D N
             ∀ z z₂, Calls Q c D N 1 t fun w =>
               roundSplitSpec L R (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂)
                 k l a b S P w c xs) :
    let L := X.stage s.1.property
    let R := X.stage s.2.property
    let Z := L.split (s := s) R
    let xs := values Z.order (Z.net k l u) Q c D N
    let C := negCosts (u ∘ Sum.inl) z
    let E := negCosts (u ∘ Sum.inr) z₂
    Bill Q c D N m t (splitData L R C E k l 0 0) xs ∧
      Meets w p f ((tickSplitSpec X s.1.property s.2.property C E k l draws pos div S P w c xs).withCost
        fun _ _ => charge n n m N t + 200) := by
  have B := bill_split z z₂ Hrun
  have hs := split_service X s.1.property (at_service hp) hlo hhi s.2.property
    (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) B (Hcall z z₂)
  exact ⟨B,tick_split X s.1.property s.2.property _ _ k l (at_tick hp) hd hs⟩

end GraphicMI.Ram.ForestRound
