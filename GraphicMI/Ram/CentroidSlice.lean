module

public import GraphicMI.Ram.CentroidBootRuns
public import GraphicMI.PackingTrial
public import GraphicMI.SplitTrace

/-!
# A compact execution for each local edge order

A request supplies just the endpoints on its own label positions.
The compaction and source construction have a common output for every
random tape. Transport both forest partitions and profits through the
supplied positions, including the case of an empty request.
-/

@[expose] public section

namespace GraphicMI.Ram

open LGraph WordRAM

variable {V E : Type*} [DecidableEq E] {G : LGraph V E} {n m N d k : ℕ}
  {K : LGraph (Fin n) (Fin m)} {v : Fin n ↪ V} {f : Fin m ↪ E}

theorem Presents.packing (h : Presents G K v f) (k : ℕ) (I : Finset (Fin m)) :
    K.Packing k I ↔ G.Packing k (I.map f) := by
  rw [← G.packing_restrict]
  simp only [Packing,h.forest_iff,G.forest_restrict]

namespace CentroidRoots

variable {S : Finset E}

def labels (u : Fin S.card ≃ ↥S) : Fin S.card ↪ E :=
  u.toEmbedding.trans (Function.Embedding.subtype _)

/-- The receipt of a single deterministic execution for the given order. -/
structure Slice (G : LGraph V E) (S : Finset E) (N d : ℕ) (name : V → ℕ)
    (u : Fin S.card ≃ ↥S) where
  n : ℕ
  graph : LGraph (Fin n) (Fin S.card)
  vertex : Fin n ↪ V
  source : Source graph N
  time : ℕ
  present : Presents G graph vertex (labels u)
  size : Fintype.card (Fin S.card ⊕ Fin S.card) ≤ N
  limit : time ≤ Boot.bound S.card
  width : wordSize 2 (Compact.input (Compact.values G (labels u) name)) ≤
    2 * ((d+3) * (Nat.log 2 (N+2) + 1) + 1)
  run : ∀ ω, let xs := Compact.input (Compact.values G (labels u) name)
             RunsTo (wordSize 2 xs) Boot.prog xs ω
               ([(selected graph S.card).card,S.card] ++ srcCells graph ++ dstCells graph ++
                 (source.stage (selected_spanning graph)).flags.toList ++ (table n source.roots).toList)
               time

namespace Slice

variable {name : V → ℕ} {u : Fin S.card ≃ ↥S}

omit [DecidableEq E] in
theorem exists_of_names (u : Fin S.card ≃ ↥S)
    (hg : ∀ e ∈ S, G.src e ≠ G.dst e) (hm : S.card + S.card ≤ N)
    (hname : Compact.Faithful G (labels u) name)
    (hkey : ∀ i, Compact.values G (labels u) name i ≤ (N+2)^d) :
    Nonempty (Slice G S N d name u) := by
  obtain ⟨hw,n,_,K,v,D,t,hv,_,ht,hr⟩ := Boot.source G (labels u) name hname
    (fun i => hg _ (u i).property) (show S.card ≤ N by omega) hkey
  exact ⟨⟨n,K,v,D,t,hv,by simpa [Fintype.card_sum] using hm,ht,hw,hr⟩⟩

variable (D : Slice G S N d name u)

theorem lift {I : Finset E} (hi : I ⊆ S) (hp : G.Packing k I) :
    ∃ J : Finset (Fin S.card), D.graph.Packing k J ∧ J.map (labels u) = I := by
  let J := (I.subtype (· ∈ S)).map u.symm.toEmbedding
  have he : J.map (labels u) = I := by
    unfold J labels
    rw [Finset.map_map]
    have hf : u.symm.toEmbedding.trans
        (u.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))) =
        Function.Embedding.subtype (· ∈ S) := by
      ext x
      simp
    rw [hf]
    exact Finset.subtype_map_of_mem (fun _ h => hi h)
  exact ⟨J,(D.present.packing _ J).mpr (he.symm ▸ hp),he⟩

def answer (a : E → ℤ) (Z : Finset (Fin S.card ⊕ Fin S.card)) (hd : Disjoint Z.toLeft Z.toRight)
    (hopt : ∀ J, D.graph.Packing (k/2 + (k-k/2)) J →
      (∑ i ∈ J, a (labels u i)) ≤ ∑ i ∈ Z.toLeft ∪ Z.toRight, a (labels u i)) :
    G.SplitAnswer S k a := by
  refine ⟨Z.toLeft.map (labels u),Z.toRight.map (labels u),
    (Finset.disjoint_map (labels u)).mpr hd,?_,?_⟩
  · rw [← Finset.map_union]
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact (u i).property
  · intro I hi hp
    obtain ⟨J,hj,he⟩ := D.lift hi hp
    rw [← Finset.map_union,← he,Finset.sum_map,Finset.sum_map]
    exact hopt J (by rwa [show k/2 + (k-k/2) = k by omega])

end Slice
end CentroidRoots
end GraphicMI.Ram
