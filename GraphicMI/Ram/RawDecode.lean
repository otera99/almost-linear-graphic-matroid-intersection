module

public import GraphicMI.Ram.RawInput
public import GraphicMI.Ram.RawBounded

/-! Decode the original-order certificate directly from its three columns. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

variable {m n r A : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {a : Fin m → ℤ} {C : Certified (Fin m)}

def decode (m A : ℕ) (ys : List ℕ) : Certified (Fin m) where
  left i := (A : ℤ) - ys.getD i 0
  right i := (A : ℤ) - ys.getD (m+i) 0
  forest := Finset.univ.filter (fun i => ys.getD (2*m+i) 0 = 1)

theorem read_fields (x y z : Fin m → ℕ) (i : Fin m) :
    let ys := SplitCheck.fields x y z
    ys.getD i 0 = x i ∧ ys.getD (m+i) 0 = y i ∧ ys.getD (2*m+i) 0 = z i := by
  intro ys
  have h (j : ℕ) (hj : j < m+m+m) : ys.getD j 0 = ys[j]'(by simpa [ys] using hj) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa [ys] using hj)]
    rfl
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]
  unfold ys SplitCheck.fields
  refine ⟨?_,?_,?_⟩
  · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp)]
    simp
  · rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [two_mul]

theorem Valid.decode_buffer (h : Valid G H a A C) :
    decode m A (PriceLink.buffer A (some C)) = C := by
  let ys := PriceLink.buffer A (some C)
  have hr (i : Fin m) : ys.getD i 0 = ((A:ℤ) - C.left i).toNat ∧
      ys.getD (m+i) 0 = ((A:ℤ) - C.right i).toNat ∧
      ys.getD (2*m+i) 0 = SplitCheck.indicator C.forest i := by
    dsimp only [ys,PriceLink.buffer,SplitCheck.payload,SplitCheck.certificate]
    rw [show C.forest.map (Equiv.refl _).symm.toEmbedding = C.forest by ext; simp]
    exact read_fields _ _ _ i
  have hl : (decode m A ys).left = C.left := by
    funext i
    simp only [decode,(hr i).1]
    have := h.2.1 i
    omega
  have hz : (decode m A ys).right = C.right := by
    funext i
    simp only [decode,(hr i).2.1]
    have := h.2.2 i
    omega
  have hf : (decode m A ys).forest = C.forest := by
    ext i
    simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and,(hr i).2.2]
    simp [SplitCheck.indicator]
  change Certified.mk (decode m A ys).forest (decode m A ys).left (decode m A ys).right = C
  rw [hf,hl,hz]

end GraphicMI.Ram.Raw
