module

public import GraphicMI.Ram.AllocSplit
public import GraphicMI.Ram.RoundTrace

/-! A bill identifies the concrete input, its output length and the
private workspace of its solver, even if the optimum is not unique. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Reduction MinCostFlow FlowDriver

set_option synthInstance.maxSize 8192

structure Bill (Q : Program) (c D N m t : ℕ) (I : Instance) (xs : List ℕ) : Prop where
  size : m+1 ≤ localSize I
  length : xs.length = I.m
  hosted : ∃ time out, t = 1001*time ∧ Hosted Q c D N [] I out time

variable {n r m N c D k l t : ℕ} {Q : Program} {I : Instance} {xs : List ℕ}
  {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} {L : Side G T N} {R : Side H U N}

theorem Bill.valid (h : Bill Q c D N m t I xs) : I.IsValid := by
  obtain ⟨_,_,_,ho⟩ := h.hosted
  exact ho.1.1

theorem bill_pair {a : Fin m → ℤ} (z : ℕ × ℕ) (h : PairRun Q c D k l L R a t) :
    let Z := L.pair R
    Bill Q c D N m t (pairData L R (negCosts a z) k l 0 0)
      (values Z.order (Z.net k l a) Q c D N) := by
  intro Z
  have he : Z.order.instanceOf (Z.net k l a) = pairData L R (negCosts a z) k l 0 0 :=
    L.pair_exact R _ _ z k l a
  constructor
  · simp only [localSize,pairData,pairInstance,circulationRows,sideSize]
    omega
  · rw [← he]
    simp only [values,CostNetwork.arcValues,List.length_map,List.length_finRange]
    rfl
  · obtain ⟨u,hu,rfl⟩ := h.1
    rw [← he]
    exact ⟨u,_,rfl,hu.1⟩

theorem bill_split {s : ScaledState G G} {L : Side G s.1.val N} {R : Side G s.2.val N}
    {a : Fin m ⊕ Fin m → ℤ} (z z' : ℕ × ℕ) (h : SplitRun Q c D k l s L R a t) :
    let Z := L.split (s := s) R
    Bill Q c D N m t (splitData L R (negCosts (a ∘ Sum.inl) z) (negCosts (a ∘ Sum.inr) z') k l 0 0)
      (values Z.order (Z.net k l a) Q c D N) := by
  intro Z
  have he : Z.order.instanceOf (Z.net k l a) =
      splitData L R (negCosts (a ∘ Sum.inl) z) (negCosts (a ∘ Sum.inr) z') k l 0 0 :=
    L.split_exact (s := s) R _ _ z z' k l a
  constructor
  · simp only [localSize,splitData,splitInstance,circulationRows]
    omega
  · rw [← he]
    simp only [values,CostNetwork.arcValues,List.length_map,List.length_finRange]
    rfl
  · obtain ⟨u,hu,rfl⟩ := h.1
    rw [← he]
    exact ⟨u,_,rfl,hu.1⟩

end GraphicMI.Ram.ForestRound
