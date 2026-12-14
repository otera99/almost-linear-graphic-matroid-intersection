module

public import GraphicMI.Ram.FlowSegments

/-! A side may temporarily open a solver result at two offsets. After
the call, the same array can be reopened in the other order, including
when the two calls need the very same bitmap. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep IndexOrder

set_option synthInstance.maxSize 8192

def Slice (xs flow act : List ℕ) (i j : ℕ) : Prop :=
  i ≤ xs.length ∧ j ≤ xs.length ∧ ∀ dst : ℕ, ∃ frame : Assn,
    Assn.list dst xs = Assn.list (dst+i) flow * Assn.list (dst+j) act * frame

theorem of_parts {xs flow act : List ℕ} {i j : ℕ} (pre mid post : List ℕ)
    (hx : xs = pre ++ (flow ++ (mid ++ (act ++ post))))
    (hi : i = pre.length) (hj : j = pre.length + flow.length + mid.length) :
    Slice xs flow act i j := by
  subst xs i j
  refine ⟨by simp only [List.length_append]; omega,by simp only [List.length_append]; omega,?_⟩
  intro dst
  refine ⟨Assn.list dst pre * Assn.list (dst+pre.length+flow.length) mid *
    Assn.list (dst+pre.length+flow.length+mid.length+act.length) post,?_⟩
  simp only [Assn.list_append,Nat.add_assoc]
  ac_rfl

def bothSlices (xs left right a b : List ℕ) (m u v flag : ℕ) :=
  let i := flag*m
  let j := i+u
  let k := j+v+flag
  Slice xs left a i k ∧ Slice xs right b j (k+flag*m)

theorem paired_slices (left right a : List ℕ) (z : ℕ) (m : ℕ) :
    bothSlices (left ++ (right ++ (a ++ [z]))) left right a a m left.length right.length 0 := by
  refine ⟨of_parts [] right [z] rfl (by simp) (by simp),
    of_parts left [] [z] rfl (by simp) (by simp)⟩

theorem split_slices (pre left right a b : List ℕ) (z t : ℕ) (ha : a.length = pre.length) :
    bothSlices (pre ++ ((left ++ (right ++ [z])) ++ ((a ++ b) ++ [t])))
      left right a b pre.length left.length right.length 1 := by
  refine ⟨of_parts pre (right ++ [z]) (b ++ [t]) (by simp) (by simp)
    (by simp; omega),of_parts (pre ++ left) ([z] ++ a) [t] (by simp) (by simp) (by simp; omega)⟩

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (L : CentroidRoots.Side G T N) (R : CentroidRoots.Side H U N)

def supplied (xs : List ℕ) (f : L.scene.Arc → ℕ) (g : R.scene.Arc → ℕ)
    (A B : Finset (Fin m)) (flag : ℕ) :=
  bothSlices xs (tab L.order.arcs f) (tab R.order.arcs g) (bitmap (Equiv.refl _) A)
    (bitmap (Equiv.refl _) B) m (sideLen m L.o L.g) (sideLen m R.o R.g) flag

theorem pair_supplied (a : Fin m → ℤ) (k l : ℕ)
    {g : Coupling.Arc (Fin m) L.scene.Arc R.scene.Arc → ℕ}
    (hg : ((L.pair R).net k l a).Minimizes g) :
    let Z := L.pair R
    supplied L R ((Z.net k l a).arcValues Z.order.nodes Z.order.arcs g)
      (Coupling.left g) (Coupling.right g) (Coupling.selected g) (Coupling.selected g) 0 := by
  let Z := L.pair R
  have he := CodeOrder.pair_values (Equiv.refl _) L.order R.order (Z.net k l a) g
    (fun i => hg.1.1 (Coupling.label i))
  dsimp only
  erw [he]
  unfold supplied
  have hs := paired_slices (tab L.order.arcs (Coupling.left g)) (tab R.order.arcs (Coupling.right g))
    (bitmap (Equiv.refl _) (Coupling.selected g)) (g Coupling.back) m
  erw [length_tab,length_tab] at hs
  exact hs

theorem split_supplied {s : ScaledState G G} (L : CentroidRoots.Side G s.1.val N)
    (R : CentroidRoots.Side G s.2.val N) (a : Fin m ⊕ Fin m → ℤ) (k l : ℕ)
    {g : ScaledSplit.Arc (Fin m) L.scene.Arc R.scene.Arc → ℕ}
    (hg : ((L.split (s := s) R).net k l a).Minimizes g) :
    let Z := L.split (s := s) R
    supplied L R ((Z.net k l a).arcValues Z.order.nodes Z.order.arcs g)
      (ScaledSplit.left g) (ScaledSplit.right g) (Coupling.selected g).toLeft
      (Coupling.selected g).toRight 1 := by
  let Z := L.split (s := s) R
  have he := CodeOrder.split_values (Equiv.refl _) L.order R.order (Z.net k l a) g
    (fun i => hg.1.1 (Coupling.label i))
  dsimp only
  erw [he]
  unfold supplied
  have hs := split_slices (tab (Equiv.refl _) (Coupling.left g))
    (tab L.order.arcs (ScaledSplit.left g)) (tab R.order.arcs (ScaledSplit.right g))
    (bitmap (Equiv.refl _) (Coupling.selected g).toLeft)
    (bitmap (Equiv.refl _) (Coupling.selected g).toRight)
    (Coupling.right g (.inr (.inr ()))) (g Coupling.back) (by simp)
  erw [length_tab,length_tab,length_tab] at hs
  exact hs

end GraphicMI.Ram.Project
