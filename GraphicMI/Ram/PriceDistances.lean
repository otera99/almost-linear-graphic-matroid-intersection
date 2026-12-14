module

public import GraphicMI.Ram.DifferenceMain
public import GraphicMI.Ram.PriceExtraction
public import GraphicMI.Ram.FlowData

/-!
# Lemma 31, recovering distances from the augmented flow vector

The cost column stores U minus the signed arc cost. For every arc
carrying positive flow, the reduced cost is zero, so this word equals
U + D(head) - D(tail) with D the unknown negated potential.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceColumns
open WordRAM Difference

variable {V A : Type*} [Fintype V] {n m : ℕ}
  (P : CostNetwork V A) (ι : Option V ≃ Fin n) (σ : (A ⊕ V) ≃ Fin m)
  (U : ℕ) (g : A ⊕ V → ℕ)

def arcs : Arcs n m where
  src j := ι (P.augmented.tail (σ.symm j))
  dst j := ι (P.augmented.head (σ.symm j))
  cost j := ((U : ℤ) - P.augmented.cost (σ.symm j)).toNat
  flow j := g (σ.symm j)

def network (flow : List ℕ) :=
  let G := arcs P ι σ U (fun _ => 0)
  List.replicate n 0 ++ G.fromCells ++ G.toCells ++ List.ofFn G.cost ++ flow ++
    [(ι none).val,U,m,n]

theorem arcValues_eq : P.augmented.arcValues ι σ g = List.ofFn (arcs P ι σ U g).flow := by
  refine List.ext_getElem (by simp [CostNetwork.arcValues]) fun j hj hj' => ?_
  have hl : j < (P.augmented.toInstance ι σ).m := by
    simpa only [CostNetwork.arcValues,List.length_map,List.length_finRange] using hj
  rw [P.augmented.arcValues_get ι σ g ⟨j,hl⟩,List.getElem_ofFn]
  rfl

theorem network_eq :
    network P ι σ U (P.augmented.arcValues ι σ g) = (arcs P ι σ U g).input U (ι none) := by
  rw [arcValues_eq P ι σ U g]
  rfl

variable (π : V → ℤ) (hp : ∀ v, π v ≤ 0) (hu : ∀ v, (π v).natAbs ≤ U)

def labels (hu : ∀ v, (π v).natAbs ≤ U) : Labels where
  U := U
  D i := if hi : i < n then distances ι π ⟨i,hi⟩ else 0
  le i := by
    split
    · unfold distances
      cases ι.symm _ with
      | none => simp [CostNetwork.withSource]
      | some v =>
        have := hu v
        simp only [CostNetwork.withSource]
        omega
    · omega

omit [Fintype V] in
theorem label_at (x : Option V) :
    (labels ι U π hu).D (ι x) = (-CostNetwork.withSource π x).toNat := by
  simp [labels,distances]

omit [Fintype V] in
theorem values_eq : values (labels ι U π hu) n = List.ofFn (distances ι π) := by
  simp [values,labels]

include hp in
theorem tight (h : P.Reads g π) :
    (arcs P ι σ U g).Tight (labels ι U π hu) := by
  intro i hi
  have bounds (x : Option V) :
      CostNetwork.withSource π x ≤ 0 ∧ (CostNetwork.withSource π x).natAbs ≤ U := by
    cases x with
    | none => simp [CostNetwork.withSource]
    | some v => exact ⟨hp v,hu v⟩
  have hs := bounds (P.augmented.tail (σ.symm i))
  have ht := bounds (P.augmented.head (σ.symm i))
  have he := h (σ.symm i) hi
  simp only [arcs,Labels.diff,label_at]
  change _ = U + _ - _
  omega

variable [Fintype A] [DecidableEq V]

theorem reaches (h : P.augmented.Sends (CostNetwork.supply V) g) :
    (arcs P ι σ U g).Reaches (ι none) := by
  intro S hs i hi
  have hstep (a : A ⊕ V) (ha : 0 < g a) :
      S (ι (P.augmented.tail a)) = S (ι (P.augmented.head a)) := by
    have he := hs (σ a) (σ a).isLt
    simp only [arcs,Equiv.symm_apply_apply] at he
    exact he ha
  have hreach := P.support_induction h (fun v => S (ι v) = S (ι none)) rfl
    (fun a ha hx => (hstep a ha).symm.trans hx)
  simpa using hreach (ι.symm ⟨i,hi⟩)

include hp hu in
theorem recover (hf : P.augmented.Sends (CostNetwork.supply V) g)
    (h : P.Reads g π) (ω : ℕ → Bool) :
    let xs := network P ι σ U (P.augmented.arcValues ι σ g)
    ∃ t, RunsTo (wordSize 2 xs) Arcs.prog xs ω (List.ofFn (distances ι π)) t ∧
      t ≤ 800*(n+m+1)*(Nat.log 2 n+1) := by
  have ho : (labels ι U π hu).D (ι none) = 0 := by simp [label_at,CostNetwork.withSource]
  have hr := (arcs P ι σ U g).runs (labels ι U π hu) (ι none)
    (tight P ι σ U g π hp hu h) (reaches P ι σ U g hf) ho ω
  rw [values_eq] at hr
  rw [network_eq]
  exact hr

end GraphicMI.Ram.PriceColumns
