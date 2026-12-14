module

public import GraphicMI.CouplingPrice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Magnitudes of the potentials used for Theorem 1

On each tight arc (x,y), the increase in the negative part of the
potential is at most the negative part of the cost. Charge each new
integer level to such an arc. This gives a bound independent of the
number of zero-cost routing arcs and of capacities.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

variable {V A : Type*} [Fintype A] [DecidableEq V] (N : CostNetwork V A)

private theorem best_of_feasible {b : V → ℤ} {f : A → ℕ} (hf : N.Sends b f) :
    ∃ g, N.Best b g := by
  classical
  let X := ∀ i, Fin (N.cap i + 1)
  let val (x : X) i := (x i).val
  let S := Finset.univ.filter (fun x : X => N.Sends b (val x))
  let x : X := fun i => ⟨f i, Nat.lt_succ_of_le (hf.1 i)⟩
  obtain ⟨y, hy, hmin⟩ := S.exists_min_image (fun t => N.value (val t))
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  refine ⟨val y, (Finset.mem_filter.mp hy).2, ?_⟩
  intro g hg
  let z : X := fun i => ⟨g i, Nat.lt_succ_of_le (hg.1 i)⟩
  exact hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)

variable [Fintype V]

theorem reads_bound {g : A ⊕ V → ℕ} {π : V → ℤ}
    (hg : N.augmented.Sends (supply V) g) (hp : N.Reads g π) (v : V) :
    (-π v).toNat ≤ ∑ i, (-N.cost i).toNat := by
  classical
  let d (x : Option V) := (-withSource π x).toNat
  let block (i : A ⊕ V) :=
    let b := d (N.augmented.tail i)
    Finset.Ico b (b + (-N.augmented.cost i).toNat)
  let S := Finset.univ.biUnion block
  have hS : ∀ x, Finset.range (d x) ⊆ S := by
    apply N.support_induction hg (fun x => Finset.range (d x) ⊆ S)
    · simp [d, withSource]
    intro i hi h j hj
    by_cases hlt : j < d (N.augmented.tail i)
    · exact h (Finset.mem_range.mpr hlt)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by omega, ?_⟩⟩
    have he := hp i hi
    rw [Finset.mem_range] at hj
    unfold d at hj ⊢
    omega
  have hc := (Finset.card_le_card (hS (some v))).trans (Finset.card_biUnion_le)
  simpa [block, d, withSource, Fintype.sum_sum_type, augmented] using hc

theorem sourcePrices_bounds (h : ∀ f, N.Circulation f → 0 ≤ N.value f) (v : V) :
    N.sourcePrices h v ≤ 0 ∧ (N.sourcePrices h v).natAbs ≤ ∑ i, (-N.cost i).toNat := by
  have hs := Classical.choose_spec (N.augmented_optimum_value h)
  have hn : N.sourcePrices h v ≤ 0 := hs.2.1 v
  obtain ⟨f, hf, _⟩ := hs.2.2
  obtain ⟨g, hg⟩ := N.augmented.best_of_feasible hf
  have := N.reads_bound hg.1 (N.reads_sourcePrices h hg) v
  omega

theorem residual_bound {g : A → ℕ} (h : N.Minimizes g) (v : V) :
    let π := (N.residual g).sourcePrices (N.residual_nonneg g h)
    π v ≤ 0 ∧ (π v).natAbs ≤ ∑ i, (N.cost i).natAbs := by
  have hs := (N.residual g).sourcePrices_bounds (N.residual_nonneg g h) v
  refine ⟨hs.1, hs.2.trans_eq ?_⟩
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [residual, Sum.elim_inl, Sum.elim_inr]
  omega

end GraphicMI.CostNetwork

namespace GraphicMI.Coupling

variable {V W A B E : Type*} [Fintype E] [Fintype V] [Fintype W] [Fintype A] [Fintype B]
  [DecidableEq V] [DecidableEq W] (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)
  {M N r : ℕ} (a : E → ℤ) (g : Arc E A B → ℕ)

theorem rawPrice_bound (hM : Fintype.card E ≤ M) (hN : Fintype.card E ≤ N)
    (ξ : E → Fin r) (h : (network L R M (perturb a N ξ)).Minimizes g) (e : E) :
    (rawPrice L R a g hM hN ξ h e).natAbs ≤ ∑ i, (a i).natAbs := by
  let D := network L R (M + 1) a
  have hm := restore_min L R a g hM hN ξ h
  have he : (∑ i, (D.cost i).natAbs) = ∑ i, (a i).natAbs := by
    simp [D, network, Fintype.sum_sum_type]
  have hl := D.residual_bound hm (.inl (L.input e))
  have hr := D.residual_bound hm (.inl L.sink)
  dsimp only at hl hr
  rw [← he]
  change (((D.residual g).sourcePrices (D.residual_nonneg g hm) (.inl (L.input e))) -
    (D.residual g).sourcePrices (D.residual_nonneg g hm) (.inl L.sink)).natAbs ≤ _
  omega

end GraphicMI.Coupling
