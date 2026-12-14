module

public import GraphicMI.RestrictPacking
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The output type of Algorithm 3 records the actual indexed forests. -/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E D : Type*} {G : LGraph V E} {S T U : Finset E} {k l d : ℕ}

structure Blocks (G : LGraph V E) (k : ℕ) (S : Finset E) where
  assign : Fin k → Finset E
  independent : ∀ i, G.Forest (assign i)
  separate : Pairwise (fun i j => Disjoint (assign i) (assign j))
  covers : ∀ e, e ∈ S ↔ ∃ i, e ∈ assign i

namespace Blocks

theorem packing [DecidableEq E] (B : G.Blocks k S) : G.Packing k S := by
  refine ⟨B.assign,B.independent,B.separate,?_⟩
  ext e
  simp only [B.covers, Finset.mem_biUnion, Finset.mem_univ, true_and]

def empty (G : LGraph V E) (k : ℕ) : G.Blocks k ∅ where
  assign _ := ∅
  independent _ _ he := (Finset.notMem_empty _ he).elim
  separate _ _ _ := disjoint_bot_left
  covers _ := by simp

def leaf (h : G.Forest S) : G.Blocks 1 S where
  assign _ := S
  independent _ := h
  separate i j hne := (hne (Subsingleton.elim i j)).elim
  covers _ := by simp

def map (f : D ↪ E) {I : Finset D} (B : (G.restrict f).Blocks k I) :
    G.Blocks k (I.map f) where
  assign i := (B.assign i).map f
  independent i := (G.forest_restrict f _).mp (B.independent i)
  separate _ _ hij := (Finset.disjoint_map f).mpr (B.separate hij)
  covers e := by
    simp only [Finset.mem_map,B.covers]
    constructor
    · rintro ⟨a,⟨i,hi⟩,rfl⟩
      exact ⟨i,a,hi,rfl⟩
    · rintro ⟨i,a,hi,rfl⟩
      exact ⟨a,⟨i,hi⟩,rfl⟩

/-- Concatenate the two child lists without any search for another coloring. -/
def append [DecidableEq E] (B : G.Blocks k S) (C : G.Blocks l T) (hd : Disjoint S T)
    (hk : k + l = d) (hu : S ∪ T = U) : G.Blocks d U := by
  subst d U
  let a := Sum.elim B.assign C.assign
  have hcross (i : Fin k) (j : Fin l) : Disjoint (B.assign i) (C.assign j) :=
    hd.mono (fun e he => (B.covers e).mpr ⟨i,he⟩) (fun e he => (C.covers e).mpr ⟨j,he⟩)
  have hf (i : Fin k ⊕ Fin l) : G.Forest (a i) := by
    cases i with
    | inl i => exact B.independent i
    | inr j => exact C.independent j
  have hs : Pairwise fun i j => Disjoint (a i) (a j) := by
    rintro (i|i) (j|j) h
    · exact B.separate (fun he => h (congrArg Sum.inl he))
    · exact hcross i j
    · exact (hcross j i).symm
    · exact C.separate (fun he => h (congrArg Sum.inr he))
  refine ⟨a ∘ finSumFinEquiv.symm, fun i => hf _,
    fun i j hij => hs (finSumFinEquiv.symm.injective.ne hij), ?_⟩
  intro e
  rw [Finset.mem_union, B.covers, C.covers]
  constructor
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨finSumFinEquiv (.inl i), by simpa [a] using hi⟩
    · exact ⟨finSumFinEquiv (.inr j), by simpa [a] using hj⟩
  · rintro ⟨i,hi⟩
    obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
    · exact Or.inl ⟨i,by simpa [a] using hi⟩
    · exact Or.inr ⟨j,by simpa [a] using hi⟩

end Blocks

/-- Accepted output of a trial for the weighted packing problem. -/
structure Packed (G : LGraph V E) (k : ℕ) where
  labels : Finset E
  blocks : G.Blocks k labels

def Packed.Optimal [DecidableEq E] (a : E → ℤ) (B : G.Packed k) : Prop :=
  ∀ I, G.Packing k I → (∑ e ∈ I, a e) ≤ ∑ e ∈ B.labels, a e

end GraphicMI.LGraph
