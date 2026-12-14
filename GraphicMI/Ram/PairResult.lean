module

public import GraphicMI.Ram.PairGuarantee

/-! The returned words are two columns in original edge order. Zero
means absent, and a positive value j+1 names the forest j. Both the
optimal set and its two partitions can be read directly from the words. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open LGraph Normalize PackingRoot
open ColorPublisher (colors)

variable {m n r k l : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {a : Fin m → ℤ}

def labels (m off : ℕ) (ys : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => ys.getD (off+i) 0 ≠ 0

def colorClass (m off : ℕ) (ys : List ℕ) (j : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun i => ys.getD (off+i) 0 = j.val+1

structure Partition (G : LGraph (Fin n) (Fin m)) (k off : ℕ) (ys : List ℕ) : Prop where
  independent : ∀ j : Fin k, G.Forest (colorClass m off ys j)
  separate : Pairwise fun i j : Fin k => Disjoint (colorClass m off ys i) (colorClass m off ys j)
  covers : ∀ e, e ∈ labels m off ys ↔ ∃ j : Fin k, e ∈ colorClass m off ys j

structure Answer (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (k l : ℕ) (ys : List ℕ) : Prop where
  length : ys.length = 2*m
  common : labels m 0 ys = labels m m ys
  optimum : G.CommonPackingOptimum H k l a (labels m 0 ys)
  first : Partition G k 0 ys
  second : Partition H l m ys

theorem decode {S : Finset (Fin m)} (B : G.Blocks k S) (off : ℕ) (ys : List ℕ)
    (h : ∀ i : Fin m, ys.getD (off+i) 0 = (colors B)[i.val]'(by simp)) :
    labels m off ys = S ∧ Partition G k off ys := by
  have hs : labels m off ys = S := by
    ext e
    simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,h e,ColorPublisher.unused,not_not]
  have he : colorClass m off ys = B.assign := by
    funext i
    ext e
    simp only [colorClass,Finset.mem_filter,Finset.mem_univ,true_and,h e,ColorPublisher.selected]
  exact ⟨hs,fun j => by rw [he]; exact B.independent j,by rw [he]; exact B.separate,
    fun e => by rw [hs,he]; exact B.covers e⟩

theorem answer (Z : Pair G H k l)
    (hz : Z.Optimal (a ∘ Restrict.index (live G H))) : Answer G H a k l (output G H Z) := by
  let B := lift G H Z
  let ys := colors B.left ++ colors B.right
  have hr (i : ℕ) (h : i < m+m) : ys.getD i 0 = ys[i]'(by simp [ys,h]) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [ys,h])]
    rfl
  obtain ⟨hl,h₁⟩ := decode B.left 0 ys (by
    intro i
    rw [zero_add,hr _ (by omega)]
    unfold ys
    rw [List.getElem_append_left (by simp)])
  obtain ⟨hr,h₂⟩ := decode B.right m ys (by
    intro i
    rw [hr _ (by omega)]
    unfold ys
    rw [List.getElem_append_right (by simp)]
    simp)
  refine ⟨by rw [output_length,two_mul],hl.trans hr.symm,?_,h₁,h₂⟩
  change G.CommonPackingOptimum H k l a (labels m 0 ys)
  rw [hl]
  exact lift_optimal G H a hz

end GraphicMI.Ram.PairEntry
