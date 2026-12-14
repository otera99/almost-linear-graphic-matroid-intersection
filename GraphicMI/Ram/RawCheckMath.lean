module

public import GraphicMI.Ram.RawIntersection
public import GraphicMI.Ram.ArborContract
public import GraphicMI.Ram.SplitCheckCertified

/-! Connect the original-order certificate from the algorithm to the
compressed-graph checker. Bounding each submitted price word by 2*A
checks its lower signed bound as well as its upper signed bound. -/

@[expose] public section
namespace GraphicMI.Ram.Raw.Check

variable {m n r : ℕ}

theorem price_bounds (A : ℕ) (S : Finset (Fin m)) (u z : Fin m → ℤ)
    (hu : ∀ e, u e ≤ (A : ℤ)) (hz : ∀ e, z e ≤ (A : ℤ)) :
    (∀ v ∈ (SplitCheck.certificate (.refl _) A S u z).take (m+m), v ≤ 2*A) ↔
      (∀ i, (u i).natAbs ≤ A) ∧ (∀ i, (z i).natAbs ≤ A) := by
  let x := SplitCheck.codes (Equiv.refl _) A u
  let y := SplitCheck.codes (Equiv.refl _) A z
  have he : (SplitCheck.certificate (.refl _) A S u z).take (m+m) =
      List.ofFn x ++ List.ofFn y := by
    have h : m+m = (List.ofFn x ++ List.ofFn y).length := by simp
    rw [h]
    exact List.take_left
  rw [he]
  have hx (i : Fin m) : x i ≤ 2*A ↔ (u i).natAbs ≤ A := by
    have := hu i
    simp only [x,SplitCheck.codes,Equiv.refl_apply]
    omega
  have hy (i : Fin m) : y i ≤ 2*A ↔ (z i).natAbs ≤ A := by
    have := hz i
    simp only [y,SplitCheck.codes,Equiv.refl_apply]
    omega
  simp only [List.mem_append,List.mem_ofFn]
  constructor
  · intro h
    exact ⟨fun i => (hx i).mp (h _ (.inl ⟨i,rfl⟩)),fun i => (hy i).mp (h _ (.inr ⟨i,rfl⟩))⟩
  · rintro ⟨h₁,h₂⟩ v (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (hx i).mpr (h₁ i)
    · exact (hy i).mpr (h₂ i)

theorem buffer (A : ℕ) (C : Certified (Fin m)) :
    PriceLink.buffer A (some C) =
      SplitCheck.certificate (.refl _) A C.forest C.left C.right := by
  dsimp only [PriceLink.buffer,SplitCheck.payload]
  rw [show C.forest.map (Equiv.refl _).symm.toEmbedding = C.forest by ext; simp]

theorem accepts_iff (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (A : ℕ) (ha : ∀ i, (a i).natAbs ≤ A) (raw : List ℕ) :
    Answer G H a A raw ↔
      SplitCheck.accepts (ArborTrial.graph G) (ArborTrial.graph H) A
        (SplitCheck.codes (.refl _) A a) raw ∧ (∀ v ∈ raw.take (m+m), v ≤ 2*A) := by
  obtain ⟨_,hG⟩ := ArborTrial.presents G
  obtain ⟨_,hH⟩ := ArborTrial.presents H
  have ha' (e) : a e ≤ (A : ℤ) := by have := ha e; omega
  rw [SplitCheck.accepts_iff (.refl _) A a hG hH ha']
  have he (S : Finset (Fin m)) : S.map (Equiv.refl _).toEmbedding = S := by ext; simp
  simp only [he]
  constructor
  · intro h
    let C := Raw.decode m A raw
    have hu (e) : C.left e ≤ (A : ℤ) := by
      have := h.left e
      unfold C
      omega
    have hz (e) : C.right e ≤ (A : ℤ) := by
      have := h.right e
      unfold C
      omega
    have hr := h.format.symm.trans (buffer A C)
    refine ⟨⟨C.forest,C.left,C.right,hr,hu,hz,h.split⟩,?_⟩
    rw [hr]
    exact (price_bounds A C.forest C.left C.right hu hz).mpr ⟨h.left,h.right⟩
  · rintro ⟨⟨S,u,z,rfl,hu,hz,hp⟩,hr⟩
    have hv : Valid G H a A ⟨S,u,z⟩ :=
      ⟨⟨⟨hp.left,hp.right,fun T hT => hp.optimal T hT.1 hT.2⟩,hp⟩,
        (price_bounds A S u z hu hz).mp hr⟩
    simpa only [buffer] using hv.answer

end GraphicMI.Ram.Raw.Check
