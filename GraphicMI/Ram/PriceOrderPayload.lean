module

public import GraphicMI.Ram.PricePolicy

/-! Ordered decoding for compact loopless inputs. The caller may use
any numbering of vertices and arcs. -/

@[expose] public section

namespace GraphicMI.Ram.PriceOrder
open WordRAM PriceColumns FlowDriver

variable {V W X Y : Type*} {m n : ℕ}
    (L : RoutingNetwork (Fin m) V X) (R : RoutingNetwork (Fin m) W Y)
    (ι : Option (V ⊕ W) ≃ Fin n)

def locations (i : Fin m) := (ι (some (.inl (L.input i)))).val+2

def origin := ι (some (.inl L.sink))

theorem payload (π : V ⊕ W → ℤ) (B : ℕ) (a : Fin m → ℤ) (F : Finset (Fin m))
    (hp : ∀ v, π v ≤ 0) (ha : ∀ e, (a e).natAbs ≤ B) :
    let d := Coupling.leftPrice L π
    let c : Certified (Fin m) := ⟨F,PriceSplit.first a d,PriceSplit.second a d⟩
    PriceColumns.result B (SplitCheck.codes (Equiv.refl _) B a)
      (locations L ι) F (distances ι π) (origin L ι) =
      SplitCheck.payload (Equiv.refl _) B c := by
  intro d c
  let e := Equiv.refl (Fin m)
  have hl : left B (distances ι π (origin L ι)) (SplitCheck.codes e B a)
      (locations L ι) (distances ι π) = SplitCheck.codes e B c.left := by
    funext i
    let v : V ⊕ W := .inl (L.input i)
    have hh : (ι (some v)).val < (List.ofFn (distances ι π)).length := by simp
    have hv := hp v
    have hs := hp (.inl L.sink)
    have hi := ha i
    rw [left,show locations L ι i = (ι (some v)).val+2 from rfl]
    simp only [Nat.succ_ne_zero,ite_false,show (ι (some v)).val+2 ≠ 1 by omega,
      Nat.add_sub_cancel,List.getD_eq_getElem _ _ hh,List.getElem_ofFn,Fin.eta,
      distances_some,origin,SplitCheck.codes,c,d,PriceSplit.first,Coupling.leftPrice]
    dsimp [v,e] at hv ⊢
    omega
  have hr : right B (distances ι π (origin L ι)) (SplitCheck.codes e B a)
      (locations L ι) (distances ι π) = SplitCheck.codes e B c.right := by
    funext i
    rw [right,hl]
    have := ha i
    dsimp [SplitCheck.codes,c,PriceSplit.second,PriceSplit.first,e]
    omega
  change PriceColumns.result B (SplitCheck.codes e B a) _ _ _ _ = _
  have he : c.forest.map e.symm.toEmbedding = F := by ext; simp [c,e]
  rw [PriceColumns.result,hl,hr,SplitCheck.payload,he]
  rfl

variable [Fintype V] [Fintype W] [Fintype X] [Fintype Y] [DecidableEq V] [DecidableEq W]
    {N D c r B t : ℕ} {Q : Program}
    (o : CodeOrder (V ⊕ W) (Coupling.Arc (Fin m) X Y)) (a : Fin m → ℤ)
    (g : Coupling.Arc (Fin m) X Y → ℕ)

def prepared (N B : ℕ) (F : Finset (Fin m)) :=
  data o.price ((Coupling.network L R (N+1) a).residual g) N (N*B) B
    (SplitCheck.codes (Equiv.refl _) B a) (locations L o.price.nodes) F
    (origin L o.price.nodes)

theorem generate (hm : Fintype.card (Fin m) ≤ N) (ξ : Fin m → Fin r)
    (hg : (Coupling.network L R N (perturb a N ξ)).Minimizes g)
    {d : ℕ} (hb : B ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ B)
    (hN : widthBound (max D d) * bits N ≤ bits N / 4000 * bits N)
    (h : let P := Coupling.network L R (N+1) a
         Receipt o.price (P.residual g) Q c D N ((P.residual g).sourcePrices
           (P.residual_nonneg g (Coupling.restore_min L R a g hm hm ξ hg))) t)
    (F : Finset (Fin m)) :
    let u := Coupling.rawPrice L R a g hm hm ξ hg
    let cert : Certified (Fin m) := ⟨F,PriceSplit.first a u,PriceSplit.second a u⟩
    let xs := prepared L R o a g N B F
    let w := wordSize (scale (max D d)+4) xs
    w ≤ widthBound (max D d)*bits N ∧ ∀ ω, ∃ s, RunsTo w (PriceDriver.prog Q c) xs ω
      (SplitCheck.payload (Equiv.refl _) B cert) s ∧ s ≤ 801*t+80*m+300 := by
  let P := Coupling.network L R (N+1) a
  have hopt := Coupling.restore_min L R a g hm hm ξ hg
  let π := (P.residual g).sourcePrices (P.residual_nonneg g hopt)
  have hsum := FlowImplementation.price_mass L R hm ha
  have hp (v) : π v ≤ 0 ∧ (π v).natAbs ≤ N*B :=
    ⟨(P.residual_bound hopt v).1,(P.residual_bound hopt v).2.trans hsum⟩
  have he (i) : (P.cost i).natAbs ≤ N*B :=
    (Finset.single_le_sum (f := fun j => (P.cost j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hsum
  have hc (i) : ((P.residual g).cost i).natAbs ≤ N*B := by
    rcases i with i|i
    · exact he i
    · simpa [CostNetwork.residual] using he i
  have hB := (hb.trans (Nat.pow_le_pow_left (Nat.le_add_right N 2) d)).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right D d))
  have hu : N*B ≤ (N+2)^(max D d+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) hB
  have ht := h.go o.price (P.residual g) hN (le_max_left _ _) hu
    (hB.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) hp hc
    (SplitCheck.codes (Equiv.refl _) B a) (locations L o.price.nodes) F
    (origin L o.price.nodes) (by simpa using hm) (SplitCheck.codes_bound _ _ _ ha)
    (fun i => Nat.add_lt_add_right (Fin.isLt _) _)
  dsimp only at ht
  rw [payload L o.price.nodes π B a F (fun v => (hp v).1) ha] at ht
  exact ht

end GraphicMI.Ram.PriceOrder
