module

public import GraphicMI.Ram.PriceFinal
public import GraphicMI.Ram.ReductionReceipt

/-!
# Transshipment and price decoding in a supplied row order

The order fixes the correspondence of the solver's actual output with
the arc columns used to recover potentials. No assumption of uniqueness
of the optimal flow is needed.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceOrder
open WordRAM MinCostFlow FlowDriver PriceColumns

variable {V A : Type*} [Fintype V]
    (o : CodeOrder (Option V) (A ⊕ V)) (P : CostNetwork V A)

def instanceOf := P.augmented.instanceD (CostNetwork.supply V) o.nodes o.arcs

theorem valid : (instanceOf o P).IsValid := P.augmented.instanceD_valid _ _ _

@[simp] theorem nodes : (instanceOf o P).n = o.n := rfl

@[simp] theorem arcs_count : (instanceOf o P).m = o.m := P.augmented.instanceD_m _ _ _

theorem capacity : (instanceOf o P).maxCapacity ≤ Fintype.card V := by
  apply P.augmented.instanceD_capacity
  · rintro (a|v)
    · exact (Nat.mul_le_mul_left _ (min_le_right (P.cap a) 1)).trans_eq (Nat.mul_one _)
    · exact le_rfl
  · rintro (_|v)
    · simp [CostNetwork.supply]
    · exact Fintype.card_pos_iff.mpr ⟨v⟩

theorem cost {B : ℕ} (h : ∀ i, (P.cost i).natAbs ≤ B) :
    (instanceOf o P).maxCost ≤ B := by
  apply P.augmented.toInstance_maxCost o.nodes o.arcs
  rintro (a|v)
  · exact h a
  · exact Nat.zero_le _

variable [Fintype A] [DecidableEq V] {Q : Program} {c N D t r U B m : ℕ} {π : V → ℤ}

def Receipt (Q : Program) (c D N : ℕ) (π : V → ℤ) (t : ℕ) :=
  ∃ g, P.augmented.Best (CostNetwork.supply V) g ∧ P.Reads g π ∧
    Hosted Q c D N [] (instanceOf o P)
      (P.augmented.outputD (CostNetwork.supply V) o.nodes o.arcs g) t

theorem Receipt.size (h : Receipt o P Q c D N π t) :
    o.n ≤ (N+2)^(D+1) ∧ o.m ≤ (N+2)^(D+1) ∧
    (o.n+o.m+2)*(bits N)^2 ≤ t := by
  obtain ⟨_,_,_,hh⟩ := h
  obtain ⟨_,_,_,ht⟩ := hh.2.2.1
  have hr : reserve (instanceOf o P) N ≤ t := (Nat.le_add_left _ _).trans ht
  simpa only [reserve,localSize,nodes,arcs_count] using
    And.intro hh.2.1.1 (And.intro hh.2.1.2.1 hr)

theorem Receipt.decode_time (h : Receipt o P Q c D N π t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    (o.n+o.m+1)*(Nat.log 2 o.n+1) ≤ t := by
  obtain ⟨hn,_,ht⟩ := h.size o P
  have hl := (Nat.log_mono_right (b := 2) (hn.trans (below N _))).trans_eq
    (Nat.log_pow (by decide) _)
  have hb : 1 ≤ bits N := Nat.succ_pos _
  have hs : D+2 ≤ widthBound D := by
    apply le_trans _ (Nat.le_mul_of_pos_left (scale D) (by omega : 0 < scale D+4))
    unfold scale
    omega
  refine (Nat.mul_le_mul (Nat.le_succ _) ?_).trans ht
  rw [pow_two]
  refine le_trans ?_ ((Nat.mul_le_mul_right (bits N) hs).trans
    (hN.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))))
  rw [show D+2 = D+1+1 from rfl,Nat.add_mul,one_mul]
  exact Nat.add_le_add hl hb

def data (N U B : ℕ) (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin o.n) :=
  PriceDriver.input N (instanceOf o P) (arcs P o.nodes o.arcs U (fun _ => 0))
    (o.nodes none) U B a idx S k

theorem Receipt.go (h : Receipt o P Q c D N π t)
    (hN : widthBound r * bits N ≤ bits N / 4000 * bits N) (hD : D ≤ r)
    (hU : U ≤ (N+2)^(r+1)) (hb : B ≤ (N+2)^(r+1))
    (hp : ∀ v, π v ≤ 0 ∧ (π v).natAbs ≤ U) (hc : ∀ i, (P.cost i).natAbs ≤ U)
    (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin o.n)
    (hm : m ≤ N) (ha : ∀ i, a i ≤ 2*B) (hj : ∀ i, idx i < o.n+2) :
    let xs := data o P N U B a idx S k
    let w := wordSize (scale r+4) xs
    w ≤ widthBound r * bits N ∧ ∀ ω, ∃ s, RunsTo w (PriceDriver.prog Q c) xs ω
      (PriceColumns.result B a idx S (distances o.nodes π) k) s ∧ s ≤ 801*t+80*m+300 := by
  have hlim : widthBound D * bits N ≤ bits N / 4000 * bits N := by
    have hs : scale D ≤ scale r := by unfold scale; omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right hs _) hs)).trans hN
  have htime := h.decode_time o P hlim
  have hn := (h.size o P).1.trans (Nat.pow_le_pow_right (by omega : 0 < N+2)
    (Nat.succ_le_succ hD))
  obtain ⟨g,hg,hr,hhost⟩ := h
  have hx := P.augmented.outputD_readback o.nodes o.arcs (CostNetwork.supply V) hg.1.1
  rw [arcValues_eq P o.nodes o.arcs U g] at hx
  have hcost (i : Fin o.m) :
      (arcs P o.nodes o.arcs U g).cost i ≤ 2*(N+2)^(r+1) := by
    have h₀ : (P.augmented.cost (o.arcs.symm i)).natAbs ≤ U := by
      cases o.arcs.symm i with
      | inl j => exact hc j
      | inr v => exact Nat.zero_le _
    simp only [arcs]
    omega
  have hu := fun v => (hp v).2
  have ho : (labels o.nodes U π hu).D (o.nodes none) = 0 := by
    simp [label_at,CostNetwork.withSource]
  obtain ⟨hw,hgo⟩ := PriceDriver.runs (arcs P o.nodes o.arcs U g) (o.nodes none) B a idx S k
    (labels o.nodes U π hu) (distances o.nodes π) hhost hx hN hD hn hm hU hb
    (fun i => (ha i).trans (Nat.mul_le_mul_left _ hb)) hj hcost
    (tight P o.nodes o.arcs U g π (fun v => (hp v).1) hu hr)
    (reaches P o.nodes o.arcs U g hg.1) ho (values_eq o.nodes U π hu)
  refine ⟨hw,fun ω => ?_⟩
  obtain ⟨s,hg',ht⟩ := hgo ω
  rw [Nat.mul_assoc 800] at ht
  exact ⟨s,hg',by omega⟩

end GraphicMI.Ram.PriceOrder
