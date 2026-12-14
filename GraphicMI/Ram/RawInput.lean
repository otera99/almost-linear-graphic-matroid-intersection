module

public import GraphicMI.Ram.RawTrial

/-! External encoding for ordinary trials. Vertex names are words and
unused names occupy no cells. Label names are the increasing row indices. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep

variable {n r m : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A base : ℕ)

def cells := srcCells G ++ dstCells G ++ srcCells H ++ dstCells H ++
    Perturb.signs (-a) ++ Perturb.mags (-a)

def layout (m base : ℕ) : Addr := ⟨4,4+m,4+2*m,4+3*m,4+4*m,4+5*m,base⟩

def inputWords := [m,N,b,A] ++ cells G H a

@[simp] theorem cells_length : (cells G H a).length = 6*m := by simp [cells]; omega

@[simp] theorem inputWords_length : (inputWords G H a N b A).length = 4+6*m := by
  rw [inputWords,List.length_append,cells_length]
  rfl

theorem layout_input : Assn.list 4 (cells G H a) = input G H a (layout m base) := by
  unfold cells input original
  dsimp only [layout]
  simp only [Assn.list_append,List.length_append,src_length,dst_length,Perturb.signs_length]
  congr 5 <;> omega

theorem layout_words :
    Assn.list 0 (inputWords G H a N b A) =
      Assn.list 0 [m,N,b,A] * input G H a (layout m base) := by
  rw [inputWords,Assn.list_append,← layout_input]
  rfl

@[simp] theorem buffer_length (C : Option (Certified (Fin m))) :
    (PriceLink.buffer A C).length = 3*m := by
  cases C <;> simp [PriceLink.buffer,SplitCheck.payload,SplitCheck.certificate,SplitCheck.fields]
  omega

end GraphicMI.Ram.Raw
