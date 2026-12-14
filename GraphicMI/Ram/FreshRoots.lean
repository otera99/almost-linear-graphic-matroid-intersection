module

public import GraphicMI.Ram.FreshPair

/-!
# A change of valid representative column cannot change a request

The centroid at a given level is determined by the input numbering and
the forest mask. For each other vertex the first edge, its other end,
the branch and the distance determine all four entries in its row.
Consequently even an existential component table returned by the RAM
can be replaced in the probability argument by a fixed valid one.
-/

@[expose] public section
namespace GraphicMI.Ram.CentroidRoots
open LGraph TreeCuts Search Search.Indexed WordRAM

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000

variable {n m r N k l : ℕ} {G : LGraph (Fin n) (Fin m)}
  {H : LGraph (Fin r) (Fin m)} {T : Finset (Fin m)}
  {P : TreeCuts G T} {s : Selector G T} {i : ℕ}

theorem AccurateAt.unique {a b : Layer n m}
    (ha : AccurateAt P s i a) (hb : AccurateAt P s i b) : a = b := by
  apply Vector.ext
  intro j hj
  let x : Fin n := ⟨j,hj⟩
  change get some none a x = get some none b x
  have hu := ha x
  have hv := hb x
  cases hx : get some none a x with
  | none => exact ((hb.none_iff x).mpr ((ha.none_iff x).mp hx)).symm
  | some u =>
    cases hy : get some none b x with
    | none => exact hx.symm.trans ((ha.none_iff x).mpr ((hb.none_iff x).mp hy))
    | some v =>
      rw [hx] at hu
      rw [hy] at hv
      change Present P _ _ u at hu
      change Present P _ _ v at hv
      have he := P.first_unique (s.root_joined P i x)
        hu.edge (hu.ends.imp And.left And.left) hv.edge (hv.ends.imp And.left And.left)
      have hp : u.parent = v.parent := by
        have h₁ := hu.ends
        have h₂ := hv.ends
        rw [he] at h₁
        grind
      have hbr := Option.some.inj (hu.branch.symm.trans hv.branch)
      have hd := hu.depth.trans hv.depth.symm
      cases u
      cases v
      congr 2

theorem Matches.unique {A : P.Arrangement N} {a b : Matrix n m N}
    (ha : Matches A a) (hb : Matches A b) : a = b := by
  apply Vector.ext
  intro j hj
  exact (ha ⟨j,hj⟩).unique (hb ⟨j,hj⟩)

namespace Source

variable (X X' : Source G N) (Y Y' : Source H N) (p : Program) (c : ℕ)
    (hk : 0 < k) (hl : 0 < l)

theorem stage_eq (ht : G.SpanningForest T) : X.stage ht = X'.stage ht := by
  have he : (X.stage ht).matrix = (X'.stage ht).matrix :=
    (X.stage ht).matchesRows.unique (X'.stage ht).matchesRows
  dsimp only [stage,prepare]
  congr 1

theorem paired_eq : X.paired Y = X'.paired Y' := by
  funext w s
  unfold paired
  rw [X.stage_eq X',Y.stage_eq Y']

theorem split_eq : X.split = X'.split := by
  funext w s
  unfold split
  rw [X.stage_eq X',X.stage_eq X']

theorem pairPlan_eq : X.pairPlan Y p c hk hl = X'.pairPlan Y' p c hk hl := by
  funext w
  exact congrArg (fun y : PairIndexed.Build G H N =>
    { PairIndexed.plan p c y X.size hk hl w with init := initial G H }) (X.paired_eq X' Y Y')

theorem splitPlan_eq (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N) :
    X.splitPlan p c hk hl hn = X'.splitPlan p c hk hl hn := by
  funext w
  exact congrArg (fun y : SplitIndexed.Build G N =>
    { SplitIndexed.plan p c y hn hk hl w with init := initial G G }) (X.split_eq X')

end Source
end GraphicMI.Ram.CentroidRoots
