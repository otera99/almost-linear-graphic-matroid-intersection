module

public import GraphicMI.Ram.PriceDriverRuns
public import GraphicMI.Ram.PriceTrial

/-!
# Recovering prices in the RAM invocation that computes the flow

The input generator uses only the instance, the numbering, the price
bound, the original weights and the selected forest. In particular, it
does not depend on any choice of optimum transshipment.
-/

@[expose] public section

namespace GraphicMI.Ram
open WordRAM PriceColumns FlowDriver

universe u

variable {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]
  {C : PriceProgram.{u}} {P : CostNetwork V A} {π : V → ℤ}
  {args : List Expr} {D N t r U B m : ℕ}

noncomputable def PriceDriver.data (N : ℕ) (P : CostNetwork V A) (U B : ℕ)
    (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin (Fintype.card (Option V))) :=
  let ι := Fintype.equivFin (Option V)
  let σ := Fintype.equivFin (A ⊕ V)
  PriceDriver.input N P.priceInput (arcs P ι σ U (fun _ => 0)) (ι none) U B a idx S k

theorem PriceProgram.Receipt.emit (h : C.Receipt args D N P π t)
    (hN : widthBound r * bits N ≤ bits N / 4000 * bits N) (hD : D ≤ r)
    (hU : U ≤ (N+2)^(r+1)) (hb : B ≤ (N+2)^(r+1))
    (hp : ∀ v, π v ≤ 0 ∧ (π v).natAbs ≤ U) (hc : ∀ i, (P.cost i).natAbs ≤ U)
    (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin (Fintype.card (Option V)))
    (hm : m ≤ N) (ha : ∀ i, a i ≤ 2*B) (hj : ∀ i, idx i < Fintype.card (Option V)+2) :
    let xs := PriceDriver.data N P U B a idx S k
    let w := wordSize (scale r+4) xs
    w ≤ widthBound r * bits N ∧ ∀ ω, ∃ s, RunsTo w (PriceDriver.prog C.program C.c) xs ω
      (PriceColumns.result B a idx S (distances (Fintype.equivFin _) π) k) s ∧
      s ≤ 801*t+80*m+300 := by
  let ι := Fintype.equivFin (Option V)
  let σ := Fintype.equivFin (A ⊕ V)
  have hlim : widthBound D * bits N ≤ bits N / 4000 * bits N := by
    have hs : scale D ≤ scale r := by unfold scale; omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right hs _) hs)).trans hN
  have htime := h.decode_time hlim
  have hn := h.size.1.trans (Nat.pow_le_pow_right (by omega : 0 < N+2)
    (Nat.succ_le_succ hD))
  obtain ⟨g,hg,hr,hhost⟩ := h
  have hx : Readback P.priceInput (P.priceOutput g) (List.ofFn (arcs P ι σ U g).flow) := by
    rw [← arcValues_eq P ι σ U g]
    exact P.augmented.outputD_readback ι σ _ hg.1.1
  have hcost (i : Fin (Fintype.card (A ⊕ V))) :
      (arcs P ι σ U g).cost i ≤ 2*(N+2)^(r+1) := by
    have h₀ : (P.augmented.cost (σ.symm i)).natAbs ≤ U := by
      cases σ.symm i with
      | inl j => exact hc j
      | inr v => exact Nat.zero_le _
    unfold arcs
    dsimp only
    omega
  have hu := fun v => (hp v).2
  have ho : (labels ι U π hu).D (ι none) = 0 := by simp [label_at,CostNetwork.withSource]
  obtain ⟨hw,hgo⟩ := PriceDriver.runs (arcs P ι σ U g) (ι none) B a idx S k
    (labels ι U π hu) (distances ι π) hhost hx hN hD hn hm hU hb
    (fun i => (ha i).trans (Nat.mul_le_mul_left _ hb)) hj hcost
    (tight P ι σ U g π (fun v => (hp v).1) hu hr) (reaches P ι σ U g hg.1)
    ho (values_eq ι U π hu)
  refine ⟨hw,fun ω => ?_⟩
  obtain ⟨s,hg',ht⟩ := hgo ω
  rw [Nat.mul_assoc 800] at ht
  exact ⟨s,hg',by omega⟩

end GraphicMI.Ram
