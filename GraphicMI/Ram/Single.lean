module

public import GraphicMI.Ram.SingleRuns
public import GraphicMI.RealPackingTrial

/-!
# Theorem 3, the case k = 1

One program outputs a bitmap in original label order. It uses only
pairwise real comparisons in the cost case. The weight case additionally
permits comparisons with zero. The labels of the result already form
the desired forest, including when all the weights are negative.
-/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank LGraph

variable {n m : ℕ} {V E : Type*} [Fintype E] [DecidableEq E]
  (G : LGraph V E) (H : LGraph (Fin n) (Fin m)) (f : Fin m ≃ E)
  {v : Fin n ↪ V}

def Solves (q : Queries) (ω : ℕ → Bool) (P : G.Packed 1 → Prop) : Prop :=
  ∃ S, Computes q H ω S ∧ ∃ B : G.Packed 1, B.labels = S.map f.toEmbedding ∧ P B

omit [Fintype E] in
theorem integer (h : Presents G H v f.toEmbedding) (hn : n ≤ 2*m)
    (q : Queries) (hq : Total q) (u : E → ℤ)
    (hu : ∀ i : Fin m, rank q m i = (u (f i)).toNat) (ω : ℕ → Bool) :
    Solves G H f q ω (Packed.Optimal u) := by
  obtain ⟨hs,ho⟩ := optimal q H h hq u hu
  exact ⟨_,computes q H hq hn ω,⟨_,Blocks.leaf hs⟩,rfl,fun T hT =>
    ho T (packing_one_iff.mp hT)⟩

theorem min_cost (h : Presents G H v f.toEmbedding) (hn : n ≤ 2*m)
    (c : E → ℝ) (ω : ℕ → Bool) :
    Solves G H f (costs f c) ω (Packed.MinCost c) := by
  have hu (i : Fin m) : rank (costs f c) m i = (costScore c (f i)).toNat := by
    have := rank_cost f c i
    omega
  obtain ⟨S,hr,B,hB,ho⟩ := integer G H f h hn _ (costs_total f c) _ hu ω
  exact ⟨S,hr,B,hB,Packed.min_cost c ho⟩

theorem max_weight (h : Presents G H v f.toEmbedding) (hn : n ≤ 2*m)
    (w : E → ℝ) (ω : ℕ → Bool) :
    Solves G H f (weights f w) ω (Packed.MaxWeight w) := by
  have hu (i : Fin m) : rank (weights f w) m i = (weightScore w (f i)).toNat := by
    have ht := rank_weight f w i
    unfold clippedScore at ht
    omega
  obtain ⟨S,hr,B,hB,ho⟩ := integer G H f h hn _ (weights_total f w) _ hu ω
  exact ⟨S,hr,B,hB,Packed.max_weight w ho⟩

end GraphicMI.Ram.Single
