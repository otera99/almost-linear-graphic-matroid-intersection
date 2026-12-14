module

public import GraphicMI.Ram.RawIntersection
public import GraphicMI.Ram.PackResult
public import GraphicMI.PriceRestore
public import GraphicMI.SpanningTrees

/-!
# Reading cardinality witnesses from the actual output arrays

The weight bound for the first result is the natural one for unit
weights. The second result uses cost mode with any costs.
-/

@[expose] public section
namespace GraphicMI.Ram

variable {m n r k : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {ys : List ℕ}

/-- Reading the first price column gives an Edmonds partition, without
an additional matroid intersection or rank computation. -/
theorem Raw.Answer.edmonds (h : Raw.Answer G H (fun _ => 1) 1 ys) :
    let C := Raw.decode m 1 ys
    let S := Finset.univ.filter (fun e => C.left e = 1)
    (∀ e, (C.left e = 1 ∧ C.right e = 0) ∨ (C.left e = 0 ∧ C.right e = 1)) ∧
    (∀ J, G.Forest J → H.Forest J → J.card ≤ C.forest.card) ∧
    C.forest.card = G.rank S + H.rank (Finset.univ \ S) := by
  intro C S
  have prices (e) : (C.left e = 1 ∧ C.right e = 0) ∨ (C.left e = 0 ∧ C.right e = 1) := by
    have he : C.left e + C.right e = 1 := h.split.sum e
    have hl : (C.left e).natAbs ≤ 1 := h.left e
    have hr : (C.right e).natAbs ≤ 1 := h.right e
    omega
  refine ⟨prices,fun J hj hj' => ?_,G.rank_certificate H h.split (fun e => ?_)⟩
  · simpa [C] using h.optimum.2.2 J ⟨hj,hj'⟩
  · exact (prices e).elim (fun h => .inr h.1) (fun h => .inl h.1)

/-- In maximum-cardinality mode, the row classes themselves give the
spanning trees whenever a packing exists. Isolated vertices count in n. -/
theorem PackCompare.Answer.spanning {x : Fin m → ℝ}
    (h : PackCompare.Answer G k false x ys) :
    (G.TreePacking k ↔ (PackCompare.labels m k ys).card = k * (n - 1)) ∧
    (G.TreePacking k → ∀ j : Fin k, G.SpanningTree (PackCompare.row m ys j)) := by
  obtain ⟨Z,_,hz,_,ho⟩ := h.optimal
  have hmin : LGraph.Packed.MinCost x Z := ho
  have hmax : G.MaximumPacking k (PackCompare.labels m k ys) := by
    rw [← hz]
    exact ⟨Z.blocks.packing,hmin.1⟩
  refine ⟨by simpa using hmax.trees_iff,fun ht => ?_⟩
  apply LGraph.trees_of_saturation h.forest h.disjoint
  have hu : Finset.univ.biUnion (PackCompare.row (k := k) m ys) = PackCompare.labels m k ys := by
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,h.cover]
  rw [hu]
  exact hmax.trees_iff.mp ht

end GraphicMI.Ram
