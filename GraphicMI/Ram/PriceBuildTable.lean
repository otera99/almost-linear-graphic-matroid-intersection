module

public import GraphicMI.Ram.PriceBuildRows
public import GraphicMI.Ram.PriceBuildDemand

/-! Exact correspondence of the concatenated residual rows, source
arcs and demand vector with the ordered extra flow instance. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM MinCostFlow IndexOrder

variable {p : ℕ} (R : Rows p) (x : Fin p → ℕ) (n : ℕ)

def extra := List.ofFn (plainRow n n 0 0 1 n)

def augmentedEdges :=
  List.ofFn (R.oriented x n false) ++ List.ofFn (R.oriented x n true) ++ extra n

def table : Instance := ⟨n+1,augmentedEdges R x n,supply n⟩

@[simp] theorem augmentedEdges_length : (augmentedEdges R x n).length = p+p+n := by
  simp [augmentedEdges,extra,Nat.add_assoc]

@[simp] theorem table_count : (table R x n).m = p+p+n := augmentedEdges_length ..

theorem table_fields :
    Field.rows (fields (table R x n)) =
      [0,0,n+1,0,0,p+p+n] ++ (arcListWords (augmentedEdges R x n) ++ bills n) := by
  have hr (t : ℕ) : (Field.raw t).record = [0,0,t] := by
    simp [Field.record,Field.code,Field.val,
      show ∀ x : ℕ, signWord (x : ℤ) = 0 by intro x; simp [signWord]]
  have he (es : List Edge) : Field.rows (es.flatMap edgeFields) = arcListWords es := by
    induction es with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,Field.rows,List.flatMap_append]
      change arcWords y ++ Field.rows (ys.flatMap edgeFields) = arcWords y ++ arcListWords ys
      rw [ih]
  simp only [fields,table,Instance.m,augmentedEdges_length,Field.rows,List.flatMap_cons,
    hr,List.flatMap_append]
  unfold Field.rows at he
  rw [he]
  rfl

theorem table_length : (fields (table R x n)).length = 2+(p+p+n)*5+(n+1) := by
  have hb : (bills n).length = (n+1)*3 := by simp [bills,supply]
  have h := Field.rows_length (fields (table R x n))
  rw [table_fields,List.length_append,List.length_append,arcListWords_length,
    augmentedEdges_length,hb] at h
  simp only [List.length_cons,List.length_nil] at h
  omega

variable {V A : Type*} (o : CodeOrder V A) (P : CostNetwork V A) (g : A → ℕ)

def rows : Rows o.m where
  src i := o.nodes (P.tail (o.arcs.symm i))
  dst i := o.nodes (P.head (o.arcs.symm i))
  cap i := P.cap (o.arcs.symm i)
  cost i := P.cost (o.arcs.symm i)

def flow (i : Fin o.m) := g (o.arcs.symm i)

theorem rows_eq : (rows o P).edges = (o.instanceOf P).edges := rfl

theorem flow_eq : List.ofFn (flow o g) = P.arcValues o.nodes o.arcs g := by
  refine List.ext_getElem (by simp [CostNetwork.arcValues]) fun j hj hj' => ?_
  have hl : j < (P.toInstance o.nodes o.arcs).m := by
    simpa only [CostNetwork.arcValues,List.length_map,List.length_finRange] using hj'
  rw [P.arcValues_get o.nodes o.arcs g ⟨j,hl⟩,List.getElem_ofFn]
  rfl

variable [Fintype V]

theorem rows_augmented :
    (PriceOrder.instanceOf o.price (P.residual g)).edges =
      augmentedEdges (rows o P) (flow o g) o.n := by
  have he : Fintype.card V = o.n := by simpa using Fintype.card_congr o.nodes
  let T := (P.residual g).augmented
  have hrow : plainRow o.n o.n 0 0 1 o.n = fun i : Fin o.n => arcRow o.n i o.n 0 := by
    funext i
    simp [plainRow]
  change tab (cat (cat o.arcs o.arcs) o.nodes) (T.numberedEdge o.price.nodes) = _
  rw [tab_cat,tab_cat]
  simp only [T,CostNetwork.numberedEdge,CostNetwork.augmented,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,CostNetwork.residual,CostNetwork.unitCap,CodeOrder.price_some,
    CodeOrder.price_none,he,augmentedEdges,extra,IndexOrder.tab,Equiv.apply_symm_apply,hrow]
  rfl

theorem demand_eq : (PriceOrder.instanceOf o.price (P.residual g)).demand = supply o.n := by
  have he : Fintype.card V = o.n := by simpa using Fintype.card_congr o.nodes
  change tab (cat o.nodes single) (fun y =>
    CostNetwork.supply V ((Equiv.optionEquivSumPUnit V).symm y)) = _
  rw [tab_cat,tab_single]
  simp only [IndexOrder.tab,Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,
    CostNetwork.supply,he,supply,List.ofFn_const]

theorem table_eq : PriceOrder.instanceOf o.price (P.residual g) =
    table (rows o P) (flow o g) o.n := by
  let I := PriceOrder.instanceOf o.price (P.residual g)
  change Instance.mk (o.n+1) I.edges I.demand = _
  rw [show I.edges = _ from rows_augmented o P g,show I.demand = _ from demand_eq o P g]
  rfl

end GraphicMI.Ram.PriceBuild
