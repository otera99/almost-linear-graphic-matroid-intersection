module

public import GraphicMI.Ram.ProjectBlock

/-! Apply the two updates to the exact solver output chosen by each policy. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM CentroidRoots LGraph Reduction FlowDriver

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {n r m N f w c D k l : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} {p Q : Program}
  (X : Source G N) (Y : Source H N) (hp : p.HasAt f (block Q c f))
  (hw : 15 < 2^w) (hN : N < 2^w)

include hp hw hN

theorem ordinary (a : Fin m → ℤ) (ht : G.SpanningForest T) (hu : H.SpanningForest U)
    (i j : Fin (classBudget N))
    (hs : sideSize m (X.stage ht).o (X.stage ht).g < 2^w)
    (hr : sideSize m (Y.stage hu).o (Y.stage hu).g < 2^w) :
    let L := X.stage ht
    let R := Y.stage hu
    let Z := L.pair R
    let xs := values Z.order (Z.net 1 1 a) Q c D N
    let t := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) a T U
    Meets w p f ((bothSpec L R xs 1 1 i.val j.val 0 (t.next₁ T i) (t.next₂ U j) w).withCost
      fun _ _ => total m L.o L.g R.o R.g 1 1) := by
  intro L R Z xs t
  obtain ⟨h₁,h₂⟩ := X.ordinary_exchange Y (prog Q c) (scale D+4) (linked hp).2.1
    (by omega) hN a ht hu i j
  apply updates hp hw hs hr h₁ h₂
  rw [Policy.step,dite_eq_left (And.intro ht hu)]
  exact pair_supplied L R a 1 1 (answer Z.order (Z.net 1 1 a) Q c D N).optimal

variable (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)
include hk' hl'

theorem paired (a : Fin m → ℤ) (s : ScaledState G H) (i : Fin (scaledAlphabet k l N))
    (hs : sideSize m (X.stage s.1.property).o (X.stage s.1.property).g < 2^w)
    (hr : sideSize m (Y.stage s.2.property).o (Y.stage s.2.property).g < 2^w) :
    let L := X.stage s.1.property
    let R := Y.stage s.2.property
    let Z := L.pair R
    let xs := values Z.order (Z.net k l a) Q c D N
    let y := (X.pairPlan Y (prog Q c) (scale D+4) hk hl a).next s i
    Meets w p f ((bothSpec L R xs k l (i.val/(2*l*classBudget N)) (i.val%(2*l*classBudget N))
      0 y.1.val y.2.val w).withCost fun _ _ => total m L.o L.g R.o R.g k l) := by
  intro L R Z xs y
  obtain ⟨h₁,h₂⟩ := X.pair_exchange Y (prog Q c) (scale D+4) (linked hp).2.1
    (by omega) hN hk hl hk' hl' a s i
  exact updates hp hw hs hr h₁ h₂ (pair_supplied L R a k l
    (answer Z.order (Z.net k l a) Q c D N).optimal)

theorem split (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (a : Fin m ⊕ Fin m → ℤ) (s : ScaledState G G) (i : Fin (scaledAlphabet k l N))
    (hs : sideSize m (X.stage s.1.property).o (X.stage s.1.property).g < 2^w)
    (hr : sideSize m (X.stage s.2.property).o (X.stage s.2.property).g < 2^w) :
    let L := X.stage s.1.property
    let R := X.stage s.2.property
    let Z := L.split (s := s) R
    let xs := values Z.order (Z.net k l a) Q c D N
    let y := (X.splitPlan (prog Q c) (scale D+4) hk hl hsize a).next s i
    Meets w p f ((bothSpec L R xs k l (i.val/(2*l*classBudget N)) (i.val%(2*l*classBudget N))
      1 y.1.val y.2.val w).withCost fun _ _ => total m L.o L.g R.o R.g k l) := by
  intro L R Z xs y
  obtain ⟨h₁,h₂⟩ := X.split_exchange (prog Q c) (scale D+4) (linked hp).2.1
    (by omega) hN hk hl hk' hl' hsize a s i
  exact updates hp hw hs hr h₁ h₂ (split_supplied (s := s) L R a k l
    (answer Z.order (Z.net k l a) Q c D N).optimal)

end GraphicMI.Ram.Project
