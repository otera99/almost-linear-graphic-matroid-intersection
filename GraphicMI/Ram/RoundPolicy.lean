module

public import GraphicMI.Ram.RoundProgram

/-! The program has the transition and cost specified by the three
trial policies. Each entry can be relocated into the caller. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM CentroidRoots LGraph Reduction FlowDriver

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {p Q : Program} {n r m N f w c D k l t : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)}
    (X : Source G N) (Y : Source H N)
    (hp : p.HasAt f (rounds Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)

include hp hlo hhi

theorem ordinary_round (hN : 1 ≤ N) (a : Fin m → ℤ) (ht : G.SpanningForest T)
    (hu : H.SpanningForest U) (i j : Fin (classBudget N)) (z : ℕ × ℕ)
    (h : PairRun Q c D 1 1 (X.stage ht) (Y.stage hu) a t) :
    let L := X.stage ht
    let R := Y.stage hu
    let Z := L.pair R
    let xs := values Z.order (Z.net 1 1 a) Q c D N
    let e := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) a T U
    Meets w p f ((roundPairSpec L R (negCosts a z) 1 1 i.val j.val (e.next₁ T i) (e.next₂ U j)
      w c xs).withCost fun _ _ => 910*(t/1001)) := by
  have hm : m ≤ N := by simpa using X.size
  obtain ⟨hw,hs,_⟩ := room hm hlo
  exact fromPair hp hlo hhi hw X.compact Y.compact hN hN z h
    (ordinary (D := D) X Y (inner hp) hw.wide hs a ht hu i j
      (side_fits _ hm hlo).1 (side_fits _ hm hlo).1)

variable (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)
include hk' hl'

theorem pair_round (a : Fin m → ℤ) (s : ScaledState G H)
    (i : Fin (scaledAlphabet k l N)) (z : ℕ × ℕ)
    (h : PairRun Q c D k l (X.stage s.1.property) (Y.stage s.2.property) a t) :
    let L := X.stage s.1.property
    let R := Y.stage s.2.property
    let Z := L.pair R
    let xs := values Z.order (Z.net k l a) Q c D N
    let y := (X.pairPlan Y (prog Q c) (scale D+4) hk hl a).next s i
    Meets w p f ((roundPairSpec L R (negCosts a z) k l (i.val/(2*l*classBudget N))
      (i.val%(2*l*classBudget N)) y.1.val y.2.val w c xs).withCost fun _ _ => 910*(t/1001)) := by
  have hm : m ≤ N := by simpa using X.size
  obtain ⟨hw,hs,_⟩ := room hm hlo
  exact fromPair hp hlo hhi hw X.compact Y.compact hk' hl' z h
    (paired (D := D) X Y (inner hp) hw.wide hs hk hl hk' hl' a s i
      (side_fits _ hm hlo).1 (side_fits _ hm hlo).1)

theorem split_round (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (a : Fin m ⊕ Fin m → ℤ) (s : ScaledState G G)
    (i : Fin (scaledAlphabet k l N)) (z z' : ℕ × ℕ)
    (h : SplitRun Q c D k l s (X.stage s.1.property) (X.stage s.2.property) a t) :
    let L := X.stage s.1.property
    let R := X.stage s.2.property
    let Z := L.split (s := s) R
    let xs := values Z.order (Z.net k l a) Q c D N
    let y := (X.splitPlan (prog Q c) (scale D+4) hk hl hsize a).next s i
    Meets w p (f+1) ((roundSplitSpec L R (negCosts (a ∘ Sum.inl) z)
      (negCosts (a ∘ Sum.inr) z') k l (i.val/(2*l*classBudget N))
      (i.val%(2*l*classBudget N)) y.1.val y.2.val w c xs).withCost fun _ _ => 910*(t/1001)) := by
  have hm : m ≤ N := by simpa using X.size
  obtain ⟨hw,hs,_⟩ := room hm hlo
  exact fromSplit hp hlo hhi hw X.compact hk' hl' z z' h
    (split (D := D) X (inner hp) hw.wide hs hk hl hk' hl' hsize a s i
      (side_fits _ hm hlo).1 (side_fits _ hm hlo).1)

end GraphicMI.Ram.Project
