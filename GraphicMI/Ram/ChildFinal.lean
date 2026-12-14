module

public import GraphicMI.Ram.ChildBoth
public import GraphicMI.Ram.ProjectPolicy
public import GraphicMI.Ram.CentroidTrace

/-! # Both recursive child inputs from the final scaled-policy circulation -/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep CentroidRoots LGraph Reduction FlowDriver

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {m n r k l N u w b A : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {p : Program} (X : Source G N) (Y : Source H N)
    (hp : p.HasAt u (Child.code u)) (hw : 18 < 2^w)
    (Q : Program) (c D : ℕ) (hk : 0 < k) (hl : 0 < l)
    (id : Fin m → ℕ)
include hp hw

theorem pair_final (a : Fin m → ℤ) (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) :
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl
    let z := perturb a N τ.1
    let s := (P z).state τ.2 (scaledRounds N b A-1)
    let L := X.stage s.1.property
    let R := Y.stage s.2.property
    let Z := L.pair R
    let xs := values Z.order (Z.net k l z) Q c D N
    let I := ScaledPlan.run P a b A τ
    Meets w p u ((pairSpec G H I id xs L.o L.g R.o R.g w).withCost fun _ _ =>
      bothTime m I.card I.card) := by
  intro P z s L R Z xs I
  have hh := Project.pair_supplied L R z k l (answer Z.order (Z.net k l z) Q c D N).optimal
  obtain ⟨hL,hR⟩ := supplied G hh
  exact pair_meets G H I id hp hw hL hR

theorem split_final (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (a : Fin m → ℤ)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hn
    let z := perturb (Sum.elim a a) N τ.1
    let s := (P z).state τ.2 (scaledRounds N b A-1)
    let L := X.stage s.1.property
    let R := X.stage s.2.property
    let Z := L.split (s := s) R
    let xs := values Z.order (Z.net k l z) Q c D N
    let I := X.splitRun (prog Q c) (scale D+4) hk hl hn a b A τ
    Meets w p u ((splitSpec G I.toLeft I.toRight id xs L.o L.g R.o R.g w).withCost fun _ _ =>
      bothTime m I.toLeft.card I.toRight.card) := by
  intro P z s L R Z xs I
  have hh := Project.split_supplied (s := s) L R z k l
    (answer Z.order (Z.net k l z) Q c D N).optimal
  obtain ⟨hL,hR⟩ := supplied G hh
  exact split_meets G I.toLeft I.toRight id hp hw hL hR

def rate (N : ℕ) := 2*Boot.rate N+900

omit hp hw in
theorem bothTime_le (hm : m ≤ N) (I J : Finset (Fin m)) :
    bothTime m I.card J.card ≤ rate N * (m+1) := by
  have bound (S : Finset (Fin m)) : Boot.bound S.card ≤ Boot.rate N * (m+1) := by
    have hs : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
    exact (Boot.bound_le (hs.trans hm)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _))
  have hi := bound I
  have hj := bound J
  unfold bothTime time rate
  nlinarith

omit hp hw in
theorem bothSpace_eq (m : ℕ) : bothSpace m = 36*m+6 := by unfold bothSpace space; omega

end GraphicMI.Ram.Child
