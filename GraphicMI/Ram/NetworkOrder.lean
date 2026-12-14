module

public import GraphicMI.Ram.GateOrder
public import GraphicMI.CouplingSolver

/-! Numbered edge records of the two reduction networks. These formulas
use only concatenation of contiguous sections, orientation and offsets. -/

@[expose] public section
namespace GraphicMI.Ram
open IndexOrder MinCostFlow

namespace CodeOrder

variable {E V W A B : Type*} {m : ℕ} (e : E ≃ Fin m) (p : CodeOrder V A) (q : CodeOrder W B)

def paired : CodeOrder (V ⊕ W) (Coupling.Arc E A B) where
  n := p.n + q.n
  m := p.m + (q.m + (m+1))
  nodes := cat p.nodes q.nodes
  arcs := cat p.arcs (cat q.arcs (cat e single))

def split : CodeOrder ((E ⊕ Unit) ⊕ V ⊕ W) (ScaledSplit.Arc E A B) where
  n := (m+1) + (p.n + q.n)
  m := m + ((p.m + (q.m + 1)) + ((m+m)+1))
  nodes := cat (cat e single) (cat p.nodes q.nodes)
  arcs := cat e (cat (cat p.arcs (cat q.arcs single)) (cat (cat e e) single))

variable (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)

theorem pair_rows (M : ℕ) (w : E → ℤ) :
    ((Coupling.network L R M w).toInstance (paired e p q).nodes (paired e p q).arcs).edges =
    routingRows p L 0 true ++ (routingRows q R p.n false ++
      (tab e (fun x => arcRow (p.nodes (L.input x)) (p.n + (q.nodes (R.input x)).val) 1 (-w x)) ++
        [arcRow (p.n + (q.nodes R.sink).val) (p.nodes L.sink) M 0])) := by
  let T := Coupling.network L R M w
  change tab (cat p.arcs (cat q.arcs (cat e single))) (T.numberedEdge (cat p.nodes q.nodes)) = _
  simp only [tab_cat,tab_single,T,CostNetwork.numberedEdge,Coupling.network,Sum.elim_inl,
    Sum.elim_inr,IndexOrder.left,IndexOrder.right,routingRows,directed,ite_true,
    Bool.false_eq_true,ite_false,zero_add,arcRow,Nat.cast_one]

theorem split_rows (M : ℕ) (w : E ⊕ E → ℤ) :
    ((ScaledSplit.network L R M w).toInstance (split e p q).nodes (split e p q).arcs).edges =
    tab e (fun x => arcRow m (e x) 1 0) ++
      ((routingRows p L (m+1) false ++ (routingRows q R (m+1+p.n) false ++
        [arcRow (m+1+(p.nodes L.sink).val) (m+1+p.n+(q.nodes R.sink).val) M 0])) ++
      ((tab e (fun x => arcRow (e x) (m+1+(p.nodes (L.input x)).val) 1 (-w (.inl x))) ++
        tab e (fun x => arcRow (e x) (m+1+p.n+(q.nodes (R.input x)).val) 1 (-w (.inr x)))) ++
        [arcRow (m+1+p.n+(q.nodes R.sink).val) m M 0])) := by
  let T := ScaledSplit.network L R M w
  change tab (cat e (cat (cat p.arcs (cat q.arcs single)) (cat (cat e e) single)))
    (T.numberedEdge (cat (cat e single) (cat p.nodes q.nodes))) = _
  simp only [tab_cat,tab_single,T,CostNetwork.numberedEdge,ScaledSplit.network,
    ScaledSplit.choice,ScaledSplit.branches,Coupling.network,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,IndexOrder.left,IndexOrder.right,single_val,Nat.add_zero,
    routingRows,directed,Bool.false_eq_true,ite_false,arcRow,Nat.cast_one,Nat.add_assoc]

end CodeOrder
end GraphicMI.Ram
