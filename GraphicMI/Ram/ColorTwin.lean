module

public import GraphicMI.Ram.ColorDFS
public import GraphicMI.Ram.ColorPrep
public import GraphicMI.Ram.CompactNames

/-!
# Searching an undirected graph given by a pair of name columns

The compressed graph contains no isolated vertices. Both directions
of each arc are explored. The timestamps on the original names are
a proof-only extension of an array indexed by compact vertices.
-/

@[expose] public section
namespace GraphicMI.Ram.Twin
variable {m n : ℕ}

def both {X : Type*} (a b : Fin m → X) : Fin (m+m) → X := Fin.addCases a b

@[simp] theorem left {X : Type*} (a b : Fin m → X) (i : Fin m) :
    both a b (i.castAdd m) = a i :=
  Fin.addCases_left (motive := fun _ => X) (left := a) (right := b) i

@[simp] theorem right {X : Type*} (a b : Fin m → X) (i : Fin m) :
    both a b (i.natAdd m) = b i :=
  Fin.addCases_right (motive := fun _ => X) (left := a) (right := b) i

theorem column_both (a b : Fin m → Fin n) :
    Flood.column (both a b) = Flood.column a ++ Flood.column b := by
  unfold Flood.column
  rw [List.ofFn_add]
  congr 1 <;> apply congrArg List.ofFn <;> funext i <;> apply congrArg Fin.val
  · exact left a b i
  · exact right a b i

variable (R : LGraph (Fin n) (Fin m)) (e : Fin m)

def visit := Flood.height (both R.src R.dst) (both R.dst R.src) (R.src e)

theorem seen (f : Fin m) : 0 < visit R e (R.src f) ↔ 0 < visit R e (R.dst f) := by
  have h := Flood.order (both R.src R.dst) (both R.dst R.src) (R.src e)
  constructor
  · simpa only [visit,left] using h.forward (f.castAdd m)
  · simpa only [visit,right] using h.forward (f.natAdd m)

theorem back (z : Fin n) (hz : 0 < visit R e z) (hn : z ≠ R.src e) :
    ∃ f, (R.src f = z ∧ visit R e (R.dst f) < visit R e z) ∨
        (R.dst f = z ∧ visit R e (R.src f) < visit R e z) := by
  obtain ⟨j,hj,_,hlt⟩ := (Flood.order (both R.src R.dst) (both R.dst R.src)
    (R.src e)).pred z hz hn
  induction j using Fin.addCases with
  | left i =>
    rw [left] at hj hlt
    exact ⟨i,.inr ⟨hj,hlt⟩⟩
  | right i =>
    rw [right] at hj hlt
    exact ⟨i,.inl ⟨hj,hlt⟩⟩

variable (H : LGraph ℕ (Fin m))

def keys := Compact.values H (.refl _) id
def size := (Compact.names (keys H)).card

noncomputable def graph : LGraph (Fin (size H)) (Fin m) := Compact.graph H (.refl _) id

structure Stamps (d : ℕ → ℕ) : Prop where
  first : 0 < d (H.src e)
  same : ∀ f, 0 < d (H.src f) ↔ 0 < d (H.dst f)
  prev : ∀ z, 0 < d z → z ≠ H.src e →
    ∃ f, (H.src f = z ∧ d (H.dst f) < d z) ∨ (H.dst f = z ∧ d (H.src f) < d z)
  src : ∀ f, visit (graph H) e ((graph H).src f) = d (H.src f)
  dst : ∀ f, visit (graph H) e ((graph H).dst f) = d (H.dst f)

theorem stamps : ∃ d, Stamps e H d := by
  classical
  obtain ⟨v,hv⟩ := Compact.presents H (Function.Embedding.refl _) id
    (fun _ _ h => h)
  let R := graph H
  let d := Function.extend v (visit R e) (fun _ => 0)
  have hd (z : Fin (size H)) : d (v z) = visit R e z := v.injective.extend_apply ..
  have hs (f) : v (R.src f) = H.src f := hv.src f
  have ht (f) : v (R.dst f) = H.dst f := hv.dst f
  have h₁ (f) : visit R e (R.src f) = d (H.src f) := by rw [← hs,hd]
  have h₂ (f) : visit R e (R.dst f) = d (H.dst f) := by rw [← ht,hd]
  refine ⟨d,?_,?_,?_,h₁,h₂⟩
  · rw [← h₁]
    exact (Flood.order ..).root
  · intro f
    rw [← h₁,← h₂]
    exact seen R e f
  · intro z hz hn
    have hm : ∃ x, v x = z := by
      by_contra h
      simp [d,h] at hz
    obtain ⟨x,rfl⟩ := hm
    rw [hd x] at hz ⊢
    obtain ⟨f,hf | hf⟩ := back R e x hz (fun h => hn ((congrArg v h).trans (hs _)))
    · exact ⟨f,.inl ⟨(hs f).symm.trans (congrArg v hf.1),by rw [← h₂]; exact hf.2⟩⟩
    · exact ⟨f,.inr ⟨(ht f).symm.trans (congrArg v hf.1),by rw [← h₁]; exact hf.2⟩⟩

end GraphicMI.Ram.Twin
