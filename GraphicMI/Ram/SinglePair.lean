module

public import GraphicMI.Ram.SingleRaw

/-!
# Total cost oracle using only comparisons of two edge costs

Even off the execution path an out-of-range address denotes the first
label whenever there is one. When there are no labels the oracle always
returns true. No real threshold or sentinel cost is needed.
-/

@[expose] public section

namespace GraphicMI.Ram

variable {m n d : ℕ} {E V : Type*}

namespace Rank

def address (hm : 0 < m) (i : ℕ) : Fin m := if hi : i < m then ⟨i,hi⟩ else ⟨0,hm⟩

variable (f : Fin m ≃ E) (c : E → ℝ)

noncomputable def pairs : Queries :=
  ⟨fun i j => if hm : 0 < m then decide (c (f (address hm i)) ≤ c (f (address hm j)))
              else true, fun _ => true⟩

theorem pairs_total : Total (pairs f c) := by
  by_cases hm : 0 < m
  · constructor
    · simp [pairs,hm]
      exact fun _ _ _ => le_trans
    · simp [pairs,hm]
      exact fun _ _ => le_total _ _
  · constructor <;> simp [pairs,hm]

theorem rank_pairs [Fintype E] (i : Fin m) :
    rank (pairs f c) m i.val = (costScore c (f i)).toNat := by
  have hm : 0 < m := i.pos
  have he : (List.range m).filter ((pairs f c).cmp i.val) =
      (List.range m).filter ((costs f c).cmp i.val) := by
    apply List.filter_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp [pairs,hm,address,i.isLt,hj',costs,read]
  have h : rank (pairs f c) m i.val = rank (costs f c) m i.val := by
    rw [rank,rank,he]
    rfl
  have := rank_cost f c i
  omega

end Rank

namespace Single
open Rank LGraph

variable [Fintype E] [DecidableEq E] (G : LGraph V E)

theorem pair_min_cost (H : LGraph (Fin n) (Fin m)) (f : Fin m ≃ E) {v : Fin n ↪ V}
    (h : Presents G H v f.toEmbedding) (hn : n ≤ 2*m) (c : E → ℝ) (ω : ℕ → Bool) :
    Solves G H f (pairs f c) ω (Packed.MinCost c) := by
  obtain ⟨S,hr,B,hB,ho⟩ :=
    integer G H f h hn _ (pairs_total f c) _ (rank_pairs f c) ω
  exact ⟨S,hr,B,hB,Packed.min_cost c ho⟩

theorem Raw.pair_min_cost (f : Fin m ≃ E) (name : V → ℕ)
    (h : Compact.Faithful G f.toEmbedding name)
    (hkey : ∀ i, Compact.values G f.toEmbedding name i ≤ (m+2)^d)
    (c : E → ℝ) (ω : ℕ → Bool) :
    Raw.Solves G f name d (pairs f c) ω (Packed.MinCost c) := by
  obtain ⟨S,hr,B,hB,ho⟩ :=
    Raw.integer G f name h hkey _ (pairs_total f c) _ (rank_pairs f c) ω
  exact ⟨S,hr,B,hB,Packed.min_cost c ho⟩

end Single
end GraphicMI.Ram
