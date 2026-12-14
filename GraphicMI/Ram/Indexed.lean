module

public import GraphicMI.ScaledPacking
public import GraphicMI.Ram.CompactNames

/-!
# Testing a packing by one forest test

An edge with index i belongs to the i-th copy of the graph.
No edge is replicated. Only incident pairs (index, vertex) need names,
so the following reduction introduces at most two vertices per edge.
-/

@[expose] public section

namespace GraphicMI.Ram.Indexed

variable {E V : Type*} {k n m : ℕ}

def graph (G : LGraph V E) (c : E → Fin k) : LGraph (Fin k × V) E :=
  ⟨fun e => (c e, G.src e), fun e => (c e, G.dst e)⟩

theorem forest_iff (G : LGraph V E) (c : E → Fin k) (S : Finset E) :
    (graph G c).Forest S ↔ ∀ i, G.Forest (S.filter fun e => c e = i) := by
  constructor
  · intro h i e he
    obtain ⟨hmem,rfl⟩ := Finset.mem_filter.mp he
    obtain ⟨d, hd, hu⟩ := h e hmem
    refine ⟨fun x => d (c e,x), hd, ?_⟩
    intro j hj hje
    obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
    simpa only [LGraph.Cross, graph, hc] using hu j hj hje
  · intro h e he
    obtain ⟨d, hd, hu⟩ := h (c e) e (Finset.mem_filter.mpr ⟨he,rfl⟩)
    refine ⟨fun p => if p.1 = c e then d p.2 else false, ?_, ?_⟩
    · simpa [LGraph.Cross, graph] using hd
    · intro j hj hje
      by_cases hc : c j = c e
      · simpa [LGraph.Cross, graph, hc] using hu j (Finset.mem_filter.mpr ⟨hj,hc⟩) hje
      · simp [LGraph.Cross, graph, hc]

theorem packing_iff [DecidableEq E] (G : LGraph V E) (S : Finset E) (hk : 0 < k) :
    G.Packing k S ↔ ∃ c : E → Fin k, (graph G c).Forest S := by
  simp only [LGraph.packing_iff_color hk, forest_iff]

theorem map_iff {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}
    {G : LGraph (Fin n) (Fin m)} (h : Presents H G v f) (c : Fin m → Fin k)
    (S : Finset (Fin m)) :
    (graph G c).Forest S ↔ ∀ i, H.Forest ((S.filter fun e => c e = i).map f) := by
  simp only [forest_iff, h.forest_iff]

theorem packing_of_map [DecidableEq E] {H : LGraph V E} {v : Fin n ↪ V} {f : Fin m ↪ E}
    {G : LGraph (Fin n) (Fin m)} (h : Presents H G v f) {c : Fin m → Fin k}
    {S : Finset (Fin m)} (hS : (graph G c).Forest S) : H.Packing k (S.map f) := by
  refine ⟨_, (map_iff h c S).mp hS, ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp he'
    obtain rfl := f.injective hyx
    exact hij ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, x, ⟨hx,_⟩, rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨c x, x, ⟨hx,rfl⟩,rfl⟩

def code (p : Fin k × Fin n) := p.1.val*n + p.2.val

theorem code_injective : Function.Injective (code (k := k) (n := n)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  change i.val*n + x.val = j.val*n + y.val at he
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hh := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega
  · obtain rfl := Fin.ext h
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel he))
  · have hh := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega

variable (G : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)

def keys := Compact.values (graph G c) (Function.Embedding.refl _) code

theorem faithful : Compact.Faithful (graph G c) (Function.Embedding.refl _) code :=
  fun _ _ he => code_injective he

theorem presents :
    ∃ (v : Fin (Compact.names (keys G c)).card ↪ Fin k × Fin n),
      Presents (graph G c) (Compact.graph (graph G c) (Function.Embedding.refl _) code)
        v (Function.Embedding.refl _) :=
  Compact.presents _ _ _ (faithful G c)

end GraphicMI.Ram.Indexed
