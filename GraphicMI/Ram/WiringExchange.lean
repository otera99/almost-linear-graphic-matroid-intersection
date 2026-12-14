module

public import GraphicMI.Ram.GateLabels
public import GraphicMI.Ram.ExchangeSelect
public import GraphicMI.Ram.ConcreteRecords

/-! The ID and tag columns computed once during gate numbering are
also the read-only inputs of the exchange scan. -/

@[expose] public section
namespace GraphicMI.Ram.CentroidRoots.Side
open LGraph TreeCuts Search.Indexed

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)} (L : Side G T N)

theorem wire_ptr {D : Type*} {g : ℕ} (gd : D ≃ Fin g) (x : Option D) :
    optIndex (GateOrder.numbered gd x) = Exchange.ptr gd x := by
  cases x <;> rfl

theorem exchange_entries (b : Bool) :
    (L.wiring.starts b).map optIndex =
    Exchange.entries (Equiv.refl _) L.matchesRows.gates L.shape.gates b := by
  rw [Wiring.starts,List.map_ofFn,Exchange.entries,Euler.table]
  apply congrArg List.ofFn
  funext i
  change optIndex ((columns G L.flags L.matrix).entry i b) = _
  rw [L.matchesRows.dense_entry,wire_ptr]
  rfl

theorem exchange_up :
    L.wiring.parents.map optIndex = Exchange.parent L.matchesRows.gates L.shape.gates := by
  rw [Wiring.parents,List.map_ofFn,Exchange.parent,Euler.table]
  apply congrArg List.ofFn
  funext i
  change optIndex ((columns G L.flags L.matrix).up i) = _
  exact (congrArg optIndex (L.matchesRows.dense_up L.flags i)).trans (wire_ptr _ _)

theorem exchange_tags (b : Bool) :
    L.tagList b =
    Exchange.tags (Equiv.refl _) (L.shape.layout (branchId m)) b := by
  rw [tagList,Exchange.tags,Euler.table]
  apply congrArg List.ofFn
  funext i
  simp only [columns,inputs,getInput,Vector.getElem_ofFn]
  change (makeInput some L.matrix G (branchId m) i).classIndex b = _
  rw [Input.classIndex,L.matchesRows.branch_id,L.matchesRows.branch_id]
  simp only [makeInput,L.matchesRows.split]
  rfl

end GraphicMI.Ram.CentroidRoots.Side
