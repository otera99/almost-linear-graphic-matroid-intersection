module

public import GraphicMI.Ram.FreshTape
public import GraphicMI.Ram.ChildFinal

/-!
# Presentations for adaptive, freshly sampled recursive requests

A presentation contains the compact graph and the source *before* its
own symbols are drawn. The next presentation may depend on every prior
symbol on the path, via the caller's context. No canonical representatives
or agreement between two presentations of the same edge set is needed.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM CentroidRoots LGraph

structure Local {V E : Type*} (G : LGraph V E) (N : ℕ) where
  m : ℕ
  n : ℕ
  graph : LGraph (Fin n) (Fin m)
  ix : Fin m ↪ E
  vertex : Fin n ↪ V
  present : Presents G graph vertex ix
  edges : Finset E
  image : Finset.univ.map ix = edges
  source : Source graph N
  size : Fintype.card (Fin m ⊕ Fin m) ≤ N

variable {V E κ : Type*} {G : LGraph V E} {N k b A : ℕ}

namespace Local

variable (D : Local G N)

@[simp] theorem edges_card : D.edges.card = D.m := by rw [← D.image]; simp

theorem span : D.m+D.m ≤ N := by simpa [Fintype.card_sum] using D.size

theorem leaf_rank : (selected D.graph D.m).card = G.rank D.edges := by
  rw [← D.image,D.present.rank,LGraph.rank_eq_of_spanningForest (selected_spanning _)]

noncomputable def child (S : Finset (Fin D.m)) (R : Source (Child.graph D.graph S) N) :
    Local G N where
  m := S.card
  n := Child.vertices D.graph S
  graph := Child.graph D.graph S
  ix := (Restrict.index S).trans D.ix
  vertex := (Child.presented D.graph S D.present).choose
  present := (Child.presented D.graph S D.present).choose_spec
  edges := S.map D.ix
  image := Restrict.labels S D.ix
  source := R
  size := by
    have h : S.card ≤ D.m := S.card_le_univ.trans_eq (by simp)
    simpa [Fintype.card_sum] using (Nat.add_le_add h h).trans D.span

theorem ordered [Preorder E] (h : StrictMono D.ix) (S : Finset (Fin D.m))
    (R : Source (Child.graph D.graph S) N) : StrictMono (D.child S R).ix :=
  h.comp (Restrict.index_mono S)

def ticket (hk : 2 ≤ k) (hu : k ≤ N) : Query N :=
  ⟨.split D.m,k/2,k-k/2,by omega,by omega,by omega,by omega⟩

@[simp] theorem weight (hk : 2 ≤ k) (hu : k ≤ N) :
    Fresh.size (D.ticket hk hu) = D.m+1 := rfl

variable [DecidableEq E]

theorem lift {I : Finset E} (hi : I ⊆ D.edges) (h : G.Packing k I) :
    ∃ J, D.graph.Packing k J ∧ J.map D.ix = I := by
  let J := Finset.univ.filter fun i => D.ix i ∈ I
  have he : J.map D.ix = I := by
    ext x
    simp only [J,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hx,rfl⟩; exact hx
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (D.image.symm ▸ hi hx)
      exact ⟨i,hx,rfl⟩
  exact ⟨J,(D.present.packing _ _).mpr (he.symm ▸ h),he⟩

variable (p : Program) (c : ℕ) (hk : 2 ≤ k) (hu : k ≤ N)
  (a : E → ℤ) (τ : Tape b A (D.ticket hk hu))

noncomputable def result :=
  D.source.splitRun p c (by omega : 0 < k/2) (by omega : 0 < k-k/2)
    D.size (a ∘ D.ix) b A τ

noncomputable def answer : G.SplitAnswer D.edges k a := by
  let I := D.result p c hk hu a τ
  obtain ⟨hd,hopt⟩ := D.source.split_correct p c (by omega : 0 < k/2)
    (by omega : 0 < k-k/2) D.size (a ∘ D.ix) τ
  refine ⟨I.toLeft.map D.ix, I.toRight.map D.ix,(Finset.disjoint_map D.ix).mpr hd,?_,?_⟩
  · rw [← Finset.map_union,← D.image]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · intro K hK hp
    obtain ⟨J,hj,he⟩ := D.lift hK hp
    rw [← Finset.map_union,← he,Finset.sum_map,Finset.sum_map]
    exact hopt J (by rwa [show k/2+(k-k/2)=k by omega])

theorem failure (hn : 0 < N) (ha : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    Risk (N^b) 1 (fun τ : Tape b A (D.ticket hk hu) => ¬ (D.answer p c hk hu a τ).Legal) := by
  classical
  have hf : Risk (N^b) 1 (fun τ : Tape b A (D.ticket hk hu) =>
      ¬ ScaledSplit.Legal D.graph (k/2) (k-k/2) (D.result p c hk hu a τ)) := by
    apply Risk.iff_count.mpr
    rw [one_mul]
    exact D.source.split_failures p c (by omega : 0 < k/2) (by omega : 0 < k-k/2)
      D.size hn (a ∘ D.ix) (fun i => ha _) b
  apply hf.mono
  intro τ hbad hgood
  exact hbad ⟨(D.present.packing _ _).mp hgood.2.1,(D.present.packing _ _).mp hgood.2.2⟩

end Local

/-- Called after the parent read, before either child read. The context
may contain the entire path, including the parent's selected labels and
solver output. Each side has its own compact representative column. -/
abbrev Choose (κ : Type*) (G : LGraph V E) (N b A : ℕ) :=
  κ → (D : Local G N) → (q : Query N) → Tape b A q → Bool →
    (I : Finset (Fin D.m)) → κ × Source (Child.graph D.graph I) N

end GraphicMI.Ram.Fresh
