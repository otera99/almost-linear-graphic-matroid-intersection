module

public import GraphicMI.Ram.OrdinarySide
public import GraphicMI.Ram.CentroidPlans

/-!
# Update calls along all three actual policies

Both calls use the same code block. The candidate, the two input
circulations and the two new masks are those of the specified policy.
The scaled sampler supplies the quotient and remainder of one draw.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph WordRAM

set_option synthInstance.maxSize 8192

variable {n r m N w k l u : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} {p : Program}

abbrev Side.call (L : Side G T N) (F : Finset (Fin m)) (f : L.scene.Arc → ℕ)
    (d i w : ℕ) (S : Finset (Fin m)) (ys : List ℕ) :=
  (L.exchangeSpec F f d i w S ys).withCost fun _ _ =>
    ScaledExchange.time m L.o L.g (Nat.clog 2 d)

namespace Source

variable (X : Source G N) (Y : Source H N) (q : Program) (c : ℕ)
  (hp : p.HasAt u (ScaledExchange.block u)) (hw : 2 < 2^w) (hN : N < 2^w)

include hp hw hN

theorem ordinary_exchange (a : Fin m → ℤ) (ht : G.SpanningForest T) (hu : H.SpanningForest U)
    (i j : Fin (classBudget N)) :
    let L := X.stage ht
    let R := Y.stage hu
    let f := ((L.pair R).joint q c a).flow
    let t := Policy.step (PairTables.policy q c (X.ordinary Y)) a T U
    Meets w p u (L.call t.candidate (Coupling.left f) 1 i.val w (t.next₁ T i)
      (Euler.table L.indexed.arcs (RoutingNetwork.close t.candidate (Coupling.left f)))) ∧
    Meets w p u (R.call t.candidate (Coupling.right f) 1 j.val w (t.next₂ U j)
      (Euler.table R.indexed.arcs (RoutingNetwork.close t.candidate (Coupling.right f)))) := by
  let L := X.stage ht
  let R := Y.stage hu
  let J := (L.pair R).joint q c a
  have ht' : Policy.step (PairTables.policy q c (X.ordinary Y)) a T U = J.round := by
    rw [Policy.step,dite_eq_left (And.intro ht hu)]
    rfl
  dsimp only
  rw [ht']
  obtain ⟨hl,hr,_⟩ := Coupling.optimal _ _ _ _ X.size _ J.optimum
  exact ⟨L.ordinary_meets _ _ i hp hw hN hl,R.ordinary_meets _ _ j hp hw hN hr⟩

variable (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)
include hk' hl'

theorem pair_exchange (a : Fin m → ℤ) (s : ScaledState G H) (i : Fin (scaledAlphabet k l N)) :
    let L := X.stage s.1.property
    let R := Y.stage s.2.property
    let P := X.pairPlan Y q c hk hl a
    let t := (X.paired Y a s).turn q c X.size k l a
    let F := P.candidate s
    let y := P.next s i
    let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm i
    Meets w p u (L.call F t.left k (i.val/(2*l*classBudget N)) w y.1.val
      (L.afterLoads F t.left hk z.1)) ∧
    Meets w p u (R.call F t.right l (i.val%(2*l*classBudget N)) w y.2.val
      (R.afterLoads F t.right hl z.2)) := by
  let t := (X.paired Y a s).turn q c X.size k l a
  let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm i
  exact ⟨(X.stage s.1.property).scaled_meets t.candidate t.left hk z.1 hp hw hN
    (hk'.trans_lt hN) t.route₁,
    (Y.stage s.2.property).scaled_meets t.candidate t.right hl z.2 hp hw hN
    (hl'.trans_lt hN) t.route₂⟩

theorem split_exchange (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (a : Fin m ⊕ Fin m → ℤ) (s : ScaledState G G) (i : Fin (scaledAlphabet k l N)) :
    let L := X.stage s.1.property
    let R := X.stage s.2.property
    let P := X.splitPlan q c hk hl hsize a
    let t := (X.split a s).turn q c hsize k l a
    let F := P.candidate s
    let y := P.next s i
    let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm i
    Meets w p u (L.call F.toLeft t.left k (i.val/(2*l*classBudget N)) w y.1.val
      (L.afterLoads F.toLeft t.left hk z.1)) ∧
    Meets w p u (R.call F.toRight t.right l (i.val%(2*l*classBudget N)) w y.2.val
      (R.afterLoads F.toRight t.right hl z.2)) := by
  let t := (X.split a s).turn q c hsize k l a
  let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm i
  exact ⟨(X.stage s.1.property).scaled_meets t.candidate.toLeft t.left hk z.1 hp hw hN
    (hk'.trans_lt hN) t.route₁,
    (X.stage s.2.property).scaled_meets t.candidate.toRight t.right hl z.2 hp hw hN
    (hl'.trans_lt hN) t.route₂⟩

end Source
end GraphicMI.Ram.CentroidRoots
