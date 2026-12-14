module

public import GraphicMI.Ram.Forest
public import Mathlib.Data.Fintype.EquivFin

/-!
# Graphs presented by endpoint arrays

Vertex numbers need only represent incident vertices. The distinct label
positions can enumerate any finite subset of a larger graph. Thus the
same scan works for a restriction, including a proposed forest to test.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM

variable {V E : Type*} {n m : ℕ} {G : LGraph V E} {H : LGraph (Fin n) (Fin m)}
  {v : Fin n ↪ V} {f : Fin m ↪ E}

structure Presents (G : LGraph V E) (H : LGraph (Fin n) (Fin m))
    (v : Fin n ↪ V) (f : Fin m ↪ E) : Prop where
  src : ∀ i, v (H.src i) = G.src (f i)
  dst : ∀ i, v (H.dst i) = G.dst (f i)

/-- Existence of a compact numbering, independent of isolated vertices.
The time bound for the scan starts from these encoded arrays. -/
theorem presents_exists (G : LGraph V E) (f : Fin m ↪ E) :
    ∃ n ≤ 2*m, ∃ (H : LGraph (Fin n) (Fin m)) (v : Fin n ↪ V), Presents G H v f := by
  classical
  let A := Finset.univ.image (G.src ∘ f)
  let B := Finset.univ.image (G.dst ∘ f)
  let U := A ∪ B
  let i := Fintype.equivFin U
  let H : LGraph (Fin (Fintype.card U)) (Fin m) :=
    ⟨fun e => i ⟨G.src (f e), Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩,
     fun e => i ⟨G.dst (f e), Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩⟩
  refine ⟨Fintype.card U, ?_, H, i.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  · have ha : A.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    have hb : B.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    rw [Fintype.card_coe, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)
  · constructor <;> intro e <;> simp [H]

namespace Presents

variable (h : Presents G H v f)
include h

theorem cross (c : V → Bool) (i : Fin m) : H.Cross (c ∘ v) i ↔ G.Cross c (f i) := by
  simp [LGraph.Cross, h.src, h.dst]

theorem extend_cut (d : Fin n → Bool) :
    ∃ c : V → Bool, ∀ i, H.Cross d i ↔ G.Cross c (f i) := by
  let c := Function.extend v d (fun _ => false)
  have hc : c ∘ v = d := funext fun i => v.injective.extend_apply d (fun _ => false) i
  exact ⟨c, fun i => by rw [← h.cross, hc]⟩

theorem forest_iff (S : Finset (Fin m)) :
    H.Forest S ↔ G.Forest (S.map f) := by
  constructor
  · intro hs e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨d, hd, ht⟩ := hs i hi
    obtain ⟨c, hc⟩ := h.extend_cut d
    refine ⟨c, (hc i).mp hd, ?_⟩
    intro j hj hji
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact mt (hc k).mpr (ht k hk (fun e => hji (congrArg f e)))
  · intro hs i hi
    obtain ⟨c, hc, ht⟩ := hs _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    exact ⟨c ∘ v, (h.cross _ _).mpr hc, fun j hj hji =>
      mt (h.cross _ _).mp (ht _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (f.injective.ne hji))⟩

theorem spans {S : Finset (Fin m)} {i : Fin m} (hs : H.Spans S i) :
    G.Spans (S.map f) (f i) := by
  intro c hc
  exact mt (h.cross _ _).mpr (hs (c ∘ v) fun j hj =>
    mt (h.cross _ _).mp (hc _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)))

theorem spanning {S : Finset (Fin m)} (hs : H.SpanningForest S) :
    G.Forest (S.map f) ∧ ∀ e ∈ Finset.univ.map f, G.Spans (S.map f) e := by
  refine ⟨(h.forest_iff S).mp hs.1, ?_⟩
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
  exact h.spans (hs.2 _)

theorem rank : G.rank (Finset.univ.map f) = H.rank Finset.univ := by
  obtain ⟨hf, hs⟩ := h.spanning (selected_spanning H)
  rw [LGraph.rank_eq_of_spanning_on (Finset.map_subset_map.mpr (Finset.subset_univ _)) hf hs,
    Finset.card_map, LGraph.rank_eq_of_spanningForest (selected_spanning H)]

theorem correct {c : ℕ} (hc : 2 ≤ c) (ω : ℕ → Bool) :
    let J := Finset.univ.map f
    ∃ out t, RunsTo (wordSize c (encode H)) forestProg (encode H) ω out t ∧
      t ≤ 25*n + 122 + m * (60 * Nat.log 2 n + 198) ∧
      G.Forest ((decode m out).map f) ∧ (∀ e ∈ J, G.Spans ((decode m out).map f) e) ∧
      out[0]? = some (G.rank J) ∧ out[1]? = some m ∧
      (out[0]? = out[1]? ↔ G.Forest J) := by
  obtain ⟨out, t, hrun, hcost, hs, hr, hm, hind⟩ := forestProg_correct H hc ω
  exact ⟨out, t, hrun, hcost, (h.spanning hs).1, (h.spanning hs).2,
    hr.trans (congrArg some h.rank.symm), hm, hind.trans (h.forest_iff _)⟩

end Presents
end GraphicMI.Ram
