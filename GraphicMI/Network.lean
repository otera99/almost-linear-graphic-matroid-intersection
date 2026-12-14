module

public import GraphicMI.GatePath
public import GraphicMI.PerturbationBudget
public import Mathlib.Data.Fintype.EquivFin

/-! Completing the routing-network construction, including the class bound. -/

@[expose] public section
namespace GraphicMI.LGraph

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] {G : LGraph V E} {T : Finset E} {N : ℕ}

namespace TreeCuts.Placement

variable {P : TreeCuts G T} (A : P.Placement N)

noncomputable def number (E : Type*) [Fintype E] : Option E ↪ ℕ :=
  ⟨fun i => (Fintype.equivFin _ i).val, fun _ _ h =>
    (Fintype.equivFin _).injective (Fin.ext h)⟩

noncomputable def layout :
    Gates.Layout (Level N × V) A.realization T (classBudget N) where
  region e := (A.layer e,A.center e)
  level r := r.1.val
  side e b := number E (P.branch (A.center e) (Gates.endpoint G e b))
  branch r i := number E (P.branch r.2 (P.far r.2 i))
  depth r i := P.dist (P.far r.2 i) r.2
  path e := P.path (G.src e) (G.dst e)
  edge_inj := Subtype.val_injective
  different e := (number E).injective.ne (A.split e)
  levels e := (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (A.layer e).isLt)).trans
    (classBudget_lower N)
  paths := P.fundamental
  cover := A.cover
  local_data e b g hg := by
    refine ⟨congrArg (number E) (A.side_eq hg),?_⟩
    change P.dist (P.far (A.center e) g.label) (A.center e) = P.dist g.child g.center
    have hf : P.far g.center g.label = g.child := g.step.farther
    rw [← (A.leg_data hg).2.1, hf]
  unique e i b a g h hg hh hl he := by
    have hl' : A.layer e = A.layer i := Fin.ext hl
    obtain ⟨hge,hgc,_⟩ := A.leg_data hg
    obtain ⟨hhi,hhc,_⟩ := A.leg_data hh
    have heq : g = h := Site.unique (hge.trans (hl'.trans hhi.symm)) he
    subst h
    exact ⟨Prod.ext hl' (hgc.symm.trans hhc),rfl⟩

end TreeCuts.Placement

/-- Every spanning forest of a loopless multigraph admits the one-sided
network used by Algorithm 1, including when the ground set is empty. -/
noncomputable def side (hl : G.Loopless) (hn : Fintype.card E ≤ N)
    (T : Finset E) (ht : G.SpanningForest T) :=
  ((G.treeCuts ht).placement hl ((Finset.card_le_univ T).trans hn)).layout.roundSide hn

end GraphicMI.LGraph
