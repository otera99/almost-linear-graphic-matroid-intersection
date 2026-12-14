module

public import GraphicMI.Ram.FlowSegments

/-! Reconstruct a forward routing table for one side in isolation.
Use one arc from the local sink to each label to close the circulation.
The copied endpoint columns are independent of the capacities. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep MinCostFlow IndexOrder CentroidRoots

variable {n m o g N : ℕ}

def rows (W : Wiring m o g) :=
  W.rows 1 0 0 false ++ List.ofFn (plainRow m 0 0 1 1 1)

@[simp] theorem size (W : Wiring m o g) :
    (rows W).length = sideLen m o g + m := by simp [rows]

variable {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)} (L : Side G T N)

theorem tails : (rows L.wiring).map Edge.tail =
    Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeTail := by
  have h := L.sections 1 0 0 false
  change routingRows _ _ _ _ = L.wiring.rows 1 0 0 false at h
  rw [rows,← h,List.map_append,routingRows,tab_map,List.map_ofFn]
  change _ = tab (cat L.order.arcs (Equiv.refl (Fin m))) (fun a =>
    (L.order.nodes ((L.shape.gates.network 1 0).closeTail a)).val)
  rw [tab_cat]
  unfold plainRow
  simp only [directed,arcRow,zero_add,Bool.false_eq_true,ite_false,
    RoutingNetwork.closeTail,Sum.elim_inl,Sum.elim_inr,mul_zero]
  rfl

theorem heads : (rows L.wiring).map Edge.head =
    Euler.endpoints L.indexed.nodes L.indexed.arcs (L.shape.gates.network 1 0).closeHead := by
  have h := L.sections 1 0 0 false
  change routingRows _ _ _ _ = L.wiring.rows 1 0 0 false at h
  rw [rows,← h,List.map_append,routingRows,tab_map,List.map_ofFn]
  change _ = tab (cat L.order.arcs (Equiv.refl (Fin m))) (fun a =>
    (L.order.nodes ((L.shape.gates.network 1 0).closeHead a)).val)
  rw [tab_cat]
  unfold plainRow
  simp only [directed,arcRow,zero_add,Bool.false_eq_true,ite_false,
    RoutingNetwork.closeHead,Sum.elim_inl,Sum.elim_inr,mul_one]
  rfl

end GraphicMI.Ram.Project
