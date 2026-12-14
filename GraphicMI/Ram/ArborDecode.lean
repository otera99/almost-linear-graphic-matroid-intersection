module

public import GraphicMI.Ram.ArborMask

/-! Reading the forest index of each input edge and the dense lower
bound witness from the actual output words. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open Fresh.Arbor ArborTrial ColorPublisher

variable {m n : ℕ} {G : LGraph (Fin n) (Fin m)}

def count (ys : List ℕ) := ys.getD 0 0
def row (m : ℕ) (ys : List ℕ) (j : Fin (count ys)) :=
  Finset.univ.filter fun i : Fin m => ys.getD (i.val+1) 0 = j.val+1
def witness (G : LGraph (Fin n) (Fin m)) (ys : List ℕ) :=
  ColorPath.decoded G (ys.drop (m+1))

structure Answer (G : LGraph (Fin n) (Fin m)) (ys : List ℕ) : Prop where
  length : ys.length = m+m+m+1
  index : ∀ i : Fin m, 1 ≤ ys.getD (i.val+1) 0 ∧ ys.getD (i.val+1) 0 ≤ count ys
  forest : ∀ j, G.Forest (row m ys j)
  disjoint : Pairwise (fun i j => Disjoint (row m ys i) (row m ys j))
  cover : ∀ e : Fin m, ∃ j, e ∈ row m ys j
  certificate : G.ArboricityCertificate (count ys)
  optimal : ∀ a, G.Packing a Finset.univ → count ys ≤ a
  dense : 0 < m → G.Dense (count ys-1) (witness G ys)
  canonical : ys.drop (m+1) = ColorPath.bitmap G (witness G ys)

theorem decode (hg : G.Loopless) (B : Boundary G) (h : B.Valid) :
    Answer G (ArborTrial.output B) := by
  have hrow (i : Fin m) :
      (ArborTrial.output B).getD (i.val+1) 0 = (colors B.high.blocks)[i.val]'(by simp) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [ArborTrial.output,List.getElem_cons_succ]
    exact List.getElem_append_left (by simp)
  have hr : row m (ArborTrial.output B) = B.high.blocks.assign := by
    funext j
    ext i
    simp only [row,Finset.mem_filter,Finset.mem_univ,true_and,hrow]
    exact ColorPublisher.selected B.high.blocks j i
  have he (i : Fin m) : ∃ j, i ∈ B.high.blocks.assign j :=
    (B.high.blocks.covers i).mp (by rw [h.full]; simp)
  have hu : (ArborTrial.output B).drop (m+1) = mask B.low.blocks := by
    rw [ArborTrial.output,List.drop_succ_cons]
    simpa only [colors_length] using List.drop_left (l₁ := colors B.high.blocks)
      (l₂ := mask B.low.blocks)
  have hd : 0 < m → G.Dense (count (ArborTrial.output B)-1) (witness G (ArborTrial.output B)) := by
    intro hm
    rw [witness,hu]
    exact mask_dense B h hg hm
  refine ⟨ArborTrial.output_length _,?_,?_,?_,?_,?_,h.least,hd,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := he i
    rw [hrow,(ColorPublisher.selected B.high.blocks j i).mpr hj]
    exact ⟨Nat.succ_pos _,j.isLt⟩
  · rw [hr]; exact B.high.blocks.independent
  · rw [hr]; exact B.high.blocks.separate
  · rw [hr]; exact he
  · refine ⟨?_,fun hm => ⟨_,hd (by simpa using hm)⟩,?_⟩
    · rw [←h.full]; exact B.high.blocks.packing
    · intro hm
      change B.hi = 0
      have := h.bounded
      simp only [Fintype.card_fin] at hm
      omega
  · rw [witness,hu]
    by_cases hm : 0 < m
    · exact mask_canonical B h hm
    exact List.ext_getElem (by simp) (fun i hi _ => by simp at hi; omega)

end GraphicMI.Ram.ArborEntry
