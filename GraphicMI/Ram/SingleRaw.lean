module

public import GraphicMI.Ram.SingleRawRuns

/-!
# Theorem 3 with k = 1, starting from input edge lists

The input columns contain arbitrary consistent nonnegative names of
incident vertices. Vertex compaction, comparison sorting, score
assignment, union-find and writing the filtered bitmap are included in
the cost of one deterministic oracle program.
-/

@[expose] public section

namespace GraphicMI.Ram.Single.Raw
open Rank LGraph

variable {m d : ℕ} {V E : Type*} [Fintype E] [DecidableEq E]
  (G : LGraph V E) (f : Fin m ≃ E) (name : V → ℕ)

def Solves (d : ℕ) (q : Queries) (ω : ℕ → Bool) (P : G.Packed 1 → Prop) : Prop :=
  ∃ S, Computes q (Compact.values G f.toEmbedding name) d ω S ∧
    ∃ B : G.Packed 1, B.labels = S.map f.toEmbedding ∧ P B

omit [Fintype E] in
theorem integer (h : Compact.Faithful G f.toEmbedding name)
    (hkey : ∀ i, Compact.values G f.toEmbedding name i ≤ (m+2)^d)
    (q : Queries) (hq : Total q) (u : E → ℤ)
    (hu : ∀ i : Fin m, rank q m i = (u (f i)).toNat) (ω : ℕ → Bool) :
    Solves G f name d q ω (Packed.Optimal u) := by
  obtain ⟨v,hv⟩ := Compact.presents G f.toEmbedding name h
  obtain ⟨hs,ho⟩ := optimal q _ hv hq u hu
  have hc := Compact.compacted_graph G f.toEmbedding name
  exact ⟨_,computes q _ _ hq hc rfl hkey ω,⟨_,Blocks.leaf hs⟩,rfl,fun T hT =>
    ho T (packing_one_iff.mp hT)⟩

theorem min_cost (h : Compact.Faithful G f.toEmbedding name)
    (hkey : ∀ i, Compact.values G f.toEmbedding name i ≤ (m+2)^d)
    (c : E → ℝ) (ω : ℕ → Bool) :
    Solves G f name d (costs f c) ω (Packed.MinCost c) := by
  have hu (i : Fin m) : rank (costs f c) m i = (costScore c (f i)).toNat := by
    have := rank_cost f c i
    omega
  obtain ⟨S,hr,B,hB,ho⟩ := integer G f name h hkey _ (costs_total f c) _ hu ω
  exact ⟨S,hr,B,hB,Packed.min_cost c ho⟩

theorem max_weight (h : Compact.Faithful G f.toEmbedding name)
    (hkey : ∀ i, Compact.values G f.toEmbedding name i ≤ (m+2)^d)
    (w : E → ℝ) (ω : ℕ → Bool) :
    Solves G f name d (weights f w) ω (Packed.MaxWeight w) := by
  have hu (i : Fin m) : rank (weights f w) m i = (weightScore w (f i)).toNat := by
    have ht := rank_weight f w i
    unfold clippedScore at ht
    omega
  obtain ⟨S,hr,B,hB,ho⟩ := integer G f name h hkey _ (weights_total f w) _ hu ω
  exact ⟨S,hr,B,hB,Packed.max_weight w ho⟩

end GraphicMI.Ram.Single.Raw
