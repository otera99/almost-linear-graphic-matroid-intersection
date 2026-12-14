module

public import GraphicMI.Ram.ForestBill
public import GraphicMI.Ram.ForestRoundSplit

/-! Forest-to-forest transitions in a fixed RAM program. Endpoints and
component representatives are read from input columns. Every other
matrix and gate table is built internally. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Project Reduction FlowDriver MinCostFlow

def service (Q : Program) (c f : ℕ) :=
  [pair (f+4) (f+2),split (f+4) (f+3),allocPair (f+26),allocSplit (f+27)] ++
    (HierarchyRAM.code (f+4) ++ Project.rounds Q c (f+26))

variable {n r m N k l a b w c D t f : ℕ} {p Q : Program} {xs : List ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U S P : Finset (Fin m)}
    (X : Source G N) (Y : Source H N) (ht : G.SpanningForest T)
    (hp : p.HasAt f (service Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)

include hp

theorem links : p.HasAt (f+4) (HierarchyRAM.code (f+4)) ∧
    p.HasAt (f+26) (Project.rounds Q c (f+26)) := by
  have h : p.HasAt (f+4) (HierarchyRAM.code (f+4) ++ Project.rounds Q c (f+26)) :=
    tail_at hp
  exact ⟨head_at h,tail_at h⟩

include hlo hhi

theorem pair_service (hu : H.SpanningForest U) (C : CostBuffer m)
    (B : Bill Q c D N m t (pairData (X.stage ht) (Y.stage hu) C k l 0 0) xs)
    (h : Calls Q c D N 0 t fun w => roundPairSpec (X.stage ht) (Y.stage hu) C k l a b S P w c xs) :
    Meets w p f ((pairSpec X Y ht hu C k l a b S P w c xs).withCost fun _ _ => charge n r m N t) := by
  obtain ⟨hp₁,hp₂⟩ := links hp
  have hm : m ≤ N := by simpa using X.size
  have ha := allocPair_meets (X.stage ht) (Y.stage hu) C k l X.compact Y.compact
    (side_fits _ hm hlo).2 (side_fits _ hm hlo).2 B.valid B.length
    (p := p) (f := f+2) (go := f+26) (hp.get (i := 2) (by simp [service])) (h hp₂ hlo hhi)
  exact pair_meets X Y ht hu C k l (hier := f+4) (go := f+2) hp.head
    (build X ht hp₁ hlo) (build Y hu hp₁ hlo) ha

theorem split_service (hu : G.SpanningForest U) (C E : CostBuffer m)
    (B : Bill Q c D N m t (splitData (X.stage ht) (X.stage hu) C E k l 0 0) xs)
    (h : Calls Q c D N 1 t fun w => roundSplitSpec (X.stage ht) (X.stage hu) C E k l a b S P w c xs) :
    Meets w p (f+1) ((splitSpec X ht hu C E k l a b S P w c xs).withCost fun _ _ =>
      charge n n m N t) := by
  obtain ⟨hp₁,hp₂⟩ := links hp
  have hm : m ≤ N := by simpa using X.size
  have ha := allocSplit_meets (X.stage ht) (X.stage hu) C E k l X.compact
    (side_fits _ hm hlo).2 (side_fits _ hm hlo).2 B.valid B.length
    (p := p) (f := f+3) (go := f+27) (hp.get (i := 3) (by simp [service])) (h hp₂ hlo hhi)
  exact split_meets X ht hu C E k l (hier := f+4) (go := f+3)
    (hp.get (i := 1) (by simp [service])) (build X ht hp₁ hlo) (build X hu hp₁ hlo) ha

end GraphicMI.Ram.ForestRound
