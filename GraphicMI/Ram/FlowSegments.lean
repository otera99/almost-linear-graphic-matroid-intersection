module

public import GraphicMI.Ram.ReductionRound
public import GraphicMI.Ram.EulerProgram

/-! The two side loads and their selected-label bitmaps are contiguous
subarrays of the actual solver result. The same bitmap is used twice in
a pair and the two copies are distinct in a split. -/

@[expose] public section
namespace GraphicMI.Ram
open IndexOrder

variable {E V W A B : Type*} {m n : ℕ}

theorem arc_values (P : CostNetwork V A) (ev : V ≃ Fin n) (ea : A ≃ Fin m) (f : A → ℕ) :
    P.arcValues ev ea f = tab ea f := by
  apply List.ext_getElem
  · simp [CostNetwork.arcValues]
  intro i hi hj
  have hi' : i < (P.toInstance ev ea).m := by simpa only [CostNetwork.arcValues,
    List.length_map,List.length_finRange] using hi
  rw [P.arcValues_get ev ea f ⟨i,hi'⟩]
  simp only [tab,List.getElem_ofFn]
  rfl

def bitmap [DecidableEq E] (e : E ≃ Fin m) (F : Finset E) :=
  tab e fun x => if x ∈ F then 1 else 0

@[simp] theorem bitmap_length [DecidableEq E] (e : E ≃ Fin m) (F : Finset E) :
    (bitmap e F).length = m := length_tab _ _

theorem close_table [DecidableEq E] (e : E ≃ Fin m) (p : A ≃ Fin n) (F : Finset E)
    (f : A → ℕ) :
    Euler.table (cat p e) (RoutingNetwork.close F f) = tab p f ++ bitmap e F := by
  change tab (cat p e) _ = _
  rw [tab_cat]
  rfl

namespace CodeOrder
variable [Fintype E] [DecidableEq E] (e : E ≃ Fin m) (p : CodeOrder V A) (q : CodeOrder W B)

theorem pair_values (P : CostNetwork (V ⊕ W) (Coupling.Arc E A B))
    (g : Coupling.Arc E A B → ℕ) (hg : ∀ a : E, g (Coupling.label a) ≤ 1) :
    P.arcValues (paired e p q).nodes (paired e p q).arcs g =
      tab p.arcs (Coupling.left g) ++ (tab q.arcs (Coupling.right g) ++
        (bitmap e (Coupling.selected g) ++ [g Coupling.back])) := by
  have he : (fun a : E => if a ∈ Coupling.selected g then 1 else 0) =
      (fun a => g (Coupling.label a)) := by
    funext a
    rw [if_congr Coupling.mem_selected rfl rfl]
    have := hg a
    split <;> omega
  rw [arc_values,bitmap,he]
  simp only [paired,tab_cat,tab_single]
  rfl

theorem split_values (P : CostNetwork ((E ⊕ Unit) ⊕ V ⊕ W) (ScaledSplit.Arc E A B))
    (g : ScaledSplit.Arc E A B → ℕ) (hg : ∀ a : E ⊕ E, g (Coupling.label a) ≤ 1) :
    P.arcValues (split e p q).nodes (split e p q).arcs g =
      tab e (Coupling.left g) ++
        ((tab p.arcs (ScaledSplit.left g) ++ (tab q.arcs (ScaledSplit.right g) ++
          [Coupling.right g (.inr (.inr ()))])) ++
        ((bitmap e (Coupling.selected g).toLeft ++ bitmap e (Coupling.selected g).toRight) ++
          [g Coupling.back])) := by
  have he : (fun a : E => if a ∈ (Coupling.selected g).toLeft then 1 else 0) =
      (fun a => g (Coupling.label (.inl a))) := by
    funext a
    simp only [Finset.mem_toLeft,Coupling.mem_selected]
    have := hg (.inl a)
    split <;> omega
  have hf : (fun a : E => if a ∈ (Coupling.selected g).toRight then 1 else 0) =
      (fun a => g (Coupling.label (.inr a))) := by
    funext a
    simp only [Finset.mem_toRight,Coupling.mem_selected]
    have := hg (.inr a)
    split <;> omega
  rw [arc_values,bitmap,bitmap,he,hf]
  simp only [split,tab_cat,tab_single]
  rfl

end CodeOrder

theorem gate_values {O D : Type*} {o g : ℕ} (e : E ≃ Fin m) (p : O ≃ Fin o)
    (q : D ≃ Fin g) (f : Gates.Arc E O D → ℕ) :
    tab (GateOrder.order e p q).arcs f =
      (Euler.table p (fun x => f (.inl (.inl x))) ++
       Euler.table q (fun x => f (.inl (.inr x)))) ++
      ((Euler.table e (fun x => f (.inr (.inl (x,false)))) ++
        Euler.table e (fun x => f (.inr (.inl (x,true))))) ++
       (Euler.table q (fun x => f (.inr (.inr (x,false)))) ++
        Euler.table q (fun x => f (.inr (.inr (x,true)))))) := by
  simp only [GateOrder.order,tab_cat,tab_columns]
  rfl

end GraphicMI.Ram
