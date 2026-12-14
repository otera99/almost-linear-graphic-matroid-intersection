module

public import GraphicMI.Ram.PriceLink

/-! The linked price body uses exactly the same optimum transshipment
and arc ordering as the charged call. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep MinCostFlow Difference FlowDriver PriceColumns

def Delivers (Q : Program) (c D N B m : ℕ) (I : Instance) (xs ys : List ℕ) (t : ℕ) :=
  (∃ out, Hosted Q c D N [] I out t) ∧
    ∀ {prog : Program} {f W : ℕ}, prog.HasAt f (code Q c f) →
      (scale D+1)*bits N ≤ W → W ≤ bits N / 4000 * bits N →
      4*(N*B) < 2^W → 3*B < 2^W →
      Meets W prog f ((spec I c W xs ys).withCost fun _ _ => 801*t+80*m+330)

variable {V W X Y : Type*} [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
    [DecidableEq V] [DecidableEq W]
    {m N D c t B r : ℕ} {Q : Program}
    (L : RoutingNetwork (Fin m) V X) (R : RoutingNetwork (Fin m) W Y)
    (o : CodeOrder (V ⊕ W) (Coupling.Arc (Fin m) X Y)) (a : Fin m → ℤ)
    (g : Coupling.Arc (Fin m) X Y → ℕ)

theorem ordered (hm : Fintype.card (Fin m) ≤ N) (ξ : Fin m → Fin r)
    (hg : (Coupling.network L R N (perturb a N ξ)).Minimizes g)
    (ha : ∀ i, (a i).natAbs ≤ B)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N)
    (h : let P := Coupling.network L R (N+1) a
         PriceOrder.Receipt o.price (P.residual g) Q c D N ((P.residual g).sourcePrices
           (P.residual_nonneg g (Coupling.restore_min L R a g hm hm ξ hg))) t)
    (F : Finset (Fin m)) :
    let u := Coupling.rawPrice L R a g hm hm ξ hg
    let cert : Certified (Fin m) := ⟨F,PriceSplit.first a u,PriceSplit.second a u⟩
    let I := PriceOrder.instanceOf o.price ((Coupling.network L R (N+1) a).residual g)
    let xs := PriceOrder.prepared L R o a g N B F
    Delivers Q c D N B m I xs (SplitCheck.payload (Equiv.refl _) B cert) t := by
  let P := Coupling.network L R (N+1) a
  have hopt := Coupling.restore_min L R a g hm hm ξ hg
  let T := P.residual g
  let π := T.sourcePrices (P.residual_nonneg g hopt)
  have hsum := FlowImplementation.price_mass L R hm ha
  have hp (v) : π v ≤ 0 := (P.residual_bound hopt v).1
  have hu (v) : (π v).natAbs ≤ N*B := (P.residual_bound hopt v).2.trans hsum
  have htime := h.decode_time o.price T hN
  obtain ⟨z,hz,hr,hhost⟩ := h
  intro u cert I xs
  refine ⟨⟨_,hhost⟩,?_⟩
  intro prog f w hprog hw hlim hU hB
  let ι := o.price.nodes
  let σ := o.price.arcs
  have hx := T.augmented.outputD_readback ι σ (CostNetwork.supply _) hz.1.1
  rw [arcValues_eq T ι σ (N*B) z] at hx
  have ho : (labels ι (N*B) π hu).D (ι none) = 0 := by
    simp [label_at,CostNetwork.withSource]
  have hcode (i) : B+SplitCheck.codes (Equiv.refl _) B a i < 2^w := by
    have := SplitCheck.codes_bound (Equiv.refl _) B a ha i
    omega
  have hd := driver_meets (arcs T ι σ (N*B) z) (ι none) B (SplitCheck.codes (Equiv.refl _) B a)
    (PriceOrder.locations L ι) F (PriceOrder.origin L ι) (labels ι (N*B) π hu) (distances ι π)
    hprog hhost hx le_rfl hw hlim hU hcode (fun i => Nat.add_lt_add_right (Fin.isLt _) _)
    (tight T ι σ (N*B) z π hp hu hr) (reaches T ι σ (N*B) z hz.1) ho (values_eq ι (N*B) π hu)
  rw [PriceOrder.payload L ι π B a F hp ha] at hd
  refine hd.withCost_mono fun _ _ => ?_
  have hk := Arcs.cost_le (n := o.price.n) (m := o.price.m)
  rw [Nat.mul_assoc 800] at hk
  unfold cost
  omega

end GraphicMI.Ram.PriceLink
