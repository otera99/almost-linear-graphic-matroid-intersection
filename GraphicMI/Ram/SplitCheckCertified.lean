module

public import GraphicMI.Ram.SplitCheck
public import GraphicMI.Ram.PriceSize
public import GraphicMI.Certified

/-!
# Theorem 1 certificates and the standalone verifier

For either construction of the optimum, every returned certificate
passes the verifier when supplied in the specified order and encoding.
Conversely every accepting raw list represents a valid certificate.
-/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM

universe u v e
variable {n r m d : ℕ} {V : Type u} {W : Type v} {E : Type e}
  {G : LGraph V E} {H : LGraph W E}
  {L : LGraph (Fin n) (Fin m)} {R : LGraph (Fin r) (Fin m)}
  {v₁ : Fin n ↪ V} {v₂ : Fin r ↪ W} (f : Fin m ≃ E)
  (B : ℕ) (a : E → ℤ)

def payload (C : Certified E) :=
  certificate f B (C.forest.map f.symm.toEmbedding) C.left C.right

variable [DecidableEq E] (hL : Presents G L v₁ f.toEmbedding)
  (hR : Presents H R v₂ f.toEmbedding) (hn : n ≤ 2*m) (hr : r ≤ 2*m)

include hL hR hn hr in
theorem certified_iff (ha : ∀ e, a e ≤ (B : ℤ)) (raw : List ℕ) (ω : ℕ → Bool) :
    let xs := input L R B (codes f B a) raw
    ∃ q t, RunsTo (wordSize 4 xs) prog xs ω [q] t ∧
      t ≤ 13000*(m+1)*(Nat.log 2 (m+2)+1) ∧ q ≤ 1 ∧
      (q = 1 ↔ ∃ C : Certified E, raw = payload f B C ∧
        (∀ e, C.left e ≤ (B : ℤ)) ∧ (∀ e, C.right e ≤ (B : ℤ)) ∧ C.Valid G H a) := by
  obtain ⟨q,t,h,k,hq,he⟩ := correct f B a hL hR ha hn hr raw ω
  refine ⟨q,t,h,k,hq,?_⟩
  rw [he]
  constructor
  · rintro ⟨S,u,z,hraw,hu,hz,hp⟩
    have hs : (S.map f.toEmbedding).map f.symm.toEmbedding = S := by ext; simp
    exact ⟨⟨S.map f.toEmbedding,u,z⟩,by simpa only [payload,hs] using hraw,hu,hz,
      ⟨hp.left,hp.right,fun T hT => hp.optimal T hT.1 hT.2⟩,hp⟩
  · rintro ⟨C,hraw,hu,hz,hp⟩
    have hs : (C.forest.map f.symm.toEmbedding).map f.toEmbedding = C.forest := by ext; simp
    exact ⟨C.forest.map f.symm.toEmbedding,C.left,C.right,hraw,hu,hz,
      by simpa only [hs] using hp.2⟩

def Checked (L : LGraph (Fin n) (Fin m)) (R : LGraph (Fin r) (Fin m))
    (C : Certified E) (d : ℕ) (ω : ℕ → Bool) : Prop :=
  let xs := input L R B (codes f B a) (payload f B C)
  wordSize 4 xs ≤ 4 * ((d+4)*(Nat.log 2 (m+2)+1)+1) ∧
    ∃ t, RunsTo (wordSize 4 xs) prog xs ω [1] t ∧
      t ≤ 13000*(m+1)*(Nat.log 2 (m+2)+1)

variable (hB : B ≤ (m+2)^d) (ha : ∀ e, (a e).natAbs ≤ B)

include hL hR hn hr hB ha in
theorem checked (C : Certified E)
    (hp : PriceSplit G.Forest H.Forest a C.forest C.left C.right)
    (hx : ∀ i, (C.left i).natAbs + (C.right i).natAbs = (a i).natAbs) (ω : ℕ → Bool) :
    Checked f B a L R C d ω := by
  obtain ⟨hw,q,t,h,k,_,he⟩ := verify f B a hL hR hn hr hB ha C.forest C.left C.right
    (fun i => (Nat.le_add_right _ _).trans ((hx i).trans_le (ha i)))
    (fun i => (Nat.le_add_left _ _).trans ((hx i).trans_le (ha i))) ω
  obtain rfl := he.mpr hp
  exact ⟨hw,t,h,k⟩

variable [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W]
  {N b A : ℕ} (hnE : Fintype.card E ≤ N) (τ : AlgorithmTape E N b A)
  {C : Certified E}

include hL hR hn hr hB ha in
theorem intersection (h : G.certified H hnE a b A τ = some C) (ω : ℕ → Bool) :
    Checked f B a L R C d ω := by
  obtain ⟨I,hI,rfl⟩ := Option.map_eq_some_iff.mp h
  exact checked f B a hL hR hn hr hB ha _ (G.intersection_price H hnE a τ hI)
    (G.intersectionPrice_abs H hnE a τ) ω

include hL hR hn hr hB ha in
theorem flow (F : FlowImplementation.{u,v,e}) (h : F.certified G H hnE a b A τ = some C)
    (ω : ℕ → Bool) : Checked f B a L R C d ω := by
  obtain ⟨I,hI,rfl⟩ := Option.map_eq_some_iff.mp h
  exact checked f B a hL hR hn hr hB ha _ (F.price_spec G H hnE a τ hI)
    (F.price_abs G H hnE a τ) ω

end GraphicMI.Ram.SplitCheck
