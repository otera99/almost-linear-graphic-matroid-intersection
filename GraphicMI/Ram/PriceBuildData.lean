module

public import GraphicMI.Ram.PriceBuildPack

/-! Identification of all arrays with the corresponding final call of
the centroid trial. In particular neither the left input addresses nor
the forest mask use any arbitrary equivalence. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM CentroidRoots

set_option synthInstance.maxSize 8192

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    (a w : Fin m → ℤ) (P : Program) (cw : ℕ)

noncomputable def base := rows (L.pair R).order (PriceOrder.restored (L.pair R) a)

noncomputable def last := (L.pair R).order.dispatch ((L.pair R).net 1 1 w) P cw N

noncomputable def vec := flow (L.pair R).order (last L R w P cw).flow

noncomputable def aug :=
  let Z := L.pair R
  rows Z.order.price ((PriceOrder.restored Z a).residual (last L R w P cw).flow).augmented

theorem aug_eq : (aug L R a w P cw).edges =
    augmentedEdges (base L R a) (vec L R w P cw) (L.pair R).order.n :=
  rows_augmented (L.pair R).order (PriceOrder.restored (L.pair R) a) (last L R w P cw).flow

theorem vec_eq : List.ofFn (vec L R w P cw) =
    let Z := L.pair R
    (Z.net 1 1 w).arcValues Z.order.nodes Z.order.arcs (last L R w P cw).flow :=
  flow_eq (L.pair R).order ((L.pair R).net 1 1 w) (last L R w P cw).flow

theorem vec_chosen : Chosen (vec L R w P cw) (Coupling.selected (last L R w P cw).flow) :=
  chosen L R _ (fun i => (last L R w P cw).optimal.1.1 (Coupling.label i))

theorem aug_bound {B : ℕ} (ha : ∀ i, (a i).natAbs ≤ B) (i) :
    ((aug L R a w P cw).cost i).natAbs ≤ B := by
  let Z := L.pair R
  let D := PriceOrder.restored Z a
  have hc (j) : (D.cost j).natAbs ≤ B := by
    rcases j with j|j|j|j
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change (-a j).natAbs ≤ _
      rw [Int.natAbs_neg]
      exact ha j
    · exact Nat.zero_le _
  let S := D.residual (last L R w P cw).flow
  change (S.augmented.cost (Z.order.price.arcs.symm i)).natAbs ≤ _
  rcases Z.order.price.arcs.symm i with (j|j)|v
  · exact hc j
  · change (-D.cost j).natAbs ≤ _
    rw [Int.natAbs_neg]
    exact hc j
  · exact Nat.zero_le _

theorem packed_eq (B : ℕ) (F : Finset (Fin m)) :
    packed (base L R a) (vec L R w P cw) (aug L R a w P cw) N B a F =
      PriceOrder.finalData (L.pair R) P cw B a w F := by
  let Z := L.pair R
  let D := PriceOrder.restored Z a
  let g := (last L R w P cw).flow
  change _ = PriceOrder.data Z.order.price (D.residual g) N (N*B) B
    (words B a) (PriceOrder.locations (Z.L.shape.gates.network 1 N) Z.order.price.nodes)
    F (PriceOrder.origin (Z.L.shape.gates.network 1 N) Z.order.price.nodes)
  rw [PriceOrder.data,PriceDriver.input,table_eq,CodeOrder.price_none]
  have hj := locations_eq L R
  have hk := origin_eq L R
  dsimp only at hj hk
  rw [hj,hk]
  unfold packed scratch
  rw [List.replicate_add,List.replicate_add]
  simp only [List.append_assoc]
  rfl

end GraphicMI.Ram.PriceBuild
