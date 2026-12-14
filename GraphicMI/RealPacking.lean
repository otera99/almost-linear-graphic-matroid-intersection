module

public import GraphicMI.OrderOptimum
public import GraphicMI.Blocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Theorem 3, comparison-based reductions for real objectives

A label gets the number of eligible labels no better than it. This is the
last position of its tie class in best-first order. Strict comparisons
are preserved. Consequently every optimum of the integer instance has
the required real objective, even when the optimizer may break ties
differently across executions.
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} [Fintype E]

/-- Positive profits for maximizing cardinality first and minimizing
real cost among maximum-cardinality packings. -/
noncomputable def costScore (c : E → ℝ) (e : E) : ℤ :=
  (Finset.univ.filter (fun i => c e ≤ c i)).card

/-- Strictly negative profits disallow negative-weight labels while
retaining the original ground set in the reduction. -/
noncomputable def weightScore (w : E → ℝ) (e : E) : ℤ :=
  if 0 ≤ w e then (Finset.univ.filter (fun i => 0 ≤ w i ∧ w i ≤ w e)).card else -1

/-- An equivalent reduction for a solver that accepts only nonnegative
profits. Filter negative-weight labels out of its answer. -/
noncomputable def clippedScore (w : E → ℝ) (e : E) := max 0 (weightScore w e)

theorem costScore_bounds (c : E → ℝ) (e : E) :
    1 ≤ costScore c e ∧ costScore c e ≤ Fintype.card E := by
  have h : 0 < (Finset.univ.filter (fun i => c e ≤ c i)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  unfold costScore
  exact ⟨Int.ofNat_le.mpr h, Int.ofNat_le.mpr (Finset.card_le_univ _)⟩

theorem positive_weightScore (w : E → ℝ) {e : E} (he : 0 ≤ w e) :
    0 < weightScore w e := by
  rw [weightScore, ite_eq_left he]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, le_rfl⟩⟩)

theorem weightScore_bounds (w : E → ℝ) (e : E) :
    -1 ≤ weightScore w e ∧ weightScore w e ≤ Fintype.card E := by
  unfold weightScore
  split
  · exact ⟨by omega, Int.ofNat_le.mpr (Finset.card_le_univ _)⟩
  · omega

theorem clippedScore_bounds (w : E → ℝ) (e : E) :
    0 ≤ clippedScore w e ∧ clippedScore w e ≤ Fintype.card E :=
  ⟨le_max_left _ _, max_le (Int.natCast_nonneg _) (weightScore_bounds w e).2⟩

theorem costScore_lt (c : E → ℝ) {x y : E} (h : c x < c y) :
    costScore c y < costScore c x := by
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  have hs : Finset.univ.filter (fun e => c y ≤ c e) ⊆
      Finset.univ.filter (fun e => c x ≤ c e) := by
    intro e he
    obtain ⟨hu, hle⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hu, h.le.trans hle⟩
  exact (Finset.ssubset_iff_of_subset hs).mpr ⟨x, by simp, by simp [h.not_ge]⟩

theorem weightScore_lt (w : E → ℝ) {x y : E} (hp : 0 < weightScore w x)
    (h : w y < w x) : weightScore w y < weightScore w x := by
  have hx : 0 ≤ w x := by
    by_contra hn
    simp [weightScore, hn] at hp
  by_cases hy : 0 ≤ w y
  · rw [weightScore, weightScore, ite_eq_left hx, ite_eq_left hy]
    apply Int.ofNat_lt.mpr
    apply Finset.card_lt_card
    have hs : Finset.univ.filter (fun e => 0 ≤ w e ∧ w e ≤ w y) ⊆
        Finset.univ.filter (fun e => 0 ≤ w e ∧ w e ≤ w x) := by
      intro e he
      obtain ⟨hu, hn, hl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hu, hn, hl.trans h.le⟩
    exact (Finset.ssubset_iff_of_subset hs).mpr ⟨x, by simp [hx], by simp [h.not_ge]⟩
  · rw [weightScore, ite_eq_right hy]
    omega

theorem costScore_congr {c d : E → ℝ} (h : ∀ x y, c x ≤ c y ↔ d x ≤ d y) :
    costScore c = costScore d := by
  funext x
  simp only [costScore, h]

theorem weightScore_congr {w p : E → ℝ} (h : ∀ x y, w x ≤ w y ↔ p x ≤ p y)
    (h0 : ∀ x, 0 ≤ w x ↔ 0 ≤ p x) : weightScore w = weightScore p := by
  funext x
  simp only [weightScore, h, h0]

namespace Augmentable

variable [DecidableEq E] {P : Finset E → Prop} (H : Augmentable P) {S : Finset E}

include H in
omit [Fintype E] in
/-- Any positive integer profits strictly reversing the cost order work,
including the distinct rank scores obtained by breaking ties arbitrarily. -/
theorem min_cost (c : E → ℝ) (a : E → ℤ) (ha : ∀ e, 0 < a e)
    (hrev : ∀ x y, c x < c y → a y < a x) (hS : P S)
    (ho : ∀ I, P I → (∑ e ∈ I, a e) ≤ ∑ e ∈ S, a e) :
    (∀ I, P I → I.card ≤ S.card) ∧
      ∀ I, P I → I.card = S.card → (∑ e ∈ S, c e) ≤ ∑ e ∈ I, c e := by
  constructor
  · intro I hi
    simpa using H.prefix_card a hS ho (fun _ => True) (fun x _ => ha x)
      (fun _ _ _ hn => (hn trivial).elim) hi (fun _ _ => trivial)
  · intro I hi he
    have h := H.compare a (fun e => -c e)
      (fun x y _ h => hrev x y (neg_lt_neg_iff.mp h)) hS ho hi
      (fun _ _ x _ => ha x) (Or.inl he)
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using h

include H in
theorem max_weight (w : E → ℝ) (hS : P S)
    (ho : ∀ I, P I → (∑ e ∈ I, weightScore w e) ≤ ∑ e ∈ S, weightScore w e) :
    ∀ I, P I → (∑ e ∈ I, w e) ≤ ∑ e ∈ S, w e := by
  have hs (e : E) (he : e ∈ S) : 0 ≤ w e := by
    by_contra hn
    have h := ho (S.erase e) (H.mono (Finset.erase_subset _ _) hS)
    have heq := Finset.add_sum_erase S (weightScore w) he
    have hv : weightScore w e = -1 := ite_eq_right hn
    omega
  intro I hi
  let J := I.filter fun e => 0 ≤ w e
  have hj : P J := H.mono (Finset.filter_subset _ _) hi
  have hl : (∑ e ∈ I, w e) ≤ ∑ e ∈ J, w e := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun e => 0 ≤ w e)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun _ he =>
      (lt_of_not_ge (Finset.mem_filter.mp he).2).le)
  exact hl.trans (H.compare (weightScore w) w (fun _ _ => weightScore_lt w) hS ho hj
    (fun _ he _ h => positive_weightScore _ ((Finset.mem_filter.mp he).2.trans h)) (Or.inr hs))

include H in
theorem max_weight_clipped (w : E → ℝ) (hS : P S)
    (ho : ∀ I, P I → (∑ e ∈ I, clippedScore w e) ≤ ∑ e ∈ S, clippedScore w e) :
    let J := S.filter fun e => 0 ≤ w e
    P J ∧ ∀ I, P I → (∑ e ∈ I, w e) ≤ ∑ e ∈ J, w e := by
  have hj := H.mono (Finset.filter_subset (fun e => 0 ≤ w e) S) hS
  refine ⟨hj, H.max_weight w hj ?_⟩
  intro I hi
  refine (Finset.sum_le_sum (fun _ _ => le_max_right _ _)).trans ((ho I hi).trans_eq ?_)
  rw [← Finset.sum_filter_of_ne (p := fun e => 0 ≤ w e)
    (f := clippedScore w) (s := S) (by
      intro e _ hn
      by_contra hx
      simp [clippedScore, weightScore, hx] at hn)]
  apply Finset.sum_congr rfl
  intro e he
  exact max_eq_right (positive_weightScore w (Finset.mem_filter.mp he).2).le

end Augmentable

namespace LGraph

variable {V : Type*} [DecidableEq E] {k : ℕ} (G : LGraph V E) {S : Finset E}

theorem packing_min_cost (c : E → ℝ) (hS : G.Packing k S)
    (ho : ∀ I, G.Packing k I → (∑ e ∈ I, costScore c e) ≤ ∑ e ∈ S, costScore c e) :
    (∀ I, G.Packing k I → I.card ≤ S.card) ∧
      ∀ I, G.Packing k I → I.card = S.card → (∑ e ∈ S, c e) ≤ ∑ e ∈ I, c e :=
  (G.packing_augmentable k).min_cost c _ (fun e => (costScore_bounds _ e).1)
    (fun _ _ => costScore_lt _) hS ho

theorem packing_max_weight (w : E → ℝ) (hS : G.Packing k S)
    (ho : ∀ I, G.Packing k I → (∑ e ∈ I, weightScore w e) ≤ ∑ e ∈ S, weightScore w e) :
    ∀ I, G.Packing k I → (∑ e ∈ I, w e) ≤ ∑ e ∈ S, w e :=
  (G.packing_augmentable k).max_weight w hS ho

variable {G} {B : G.Packed k}

theorem Packed.min_cost (c : E → ℝ) (h : B.Optimal (costScore c)) :
    (∀ I, G.Packing k I → I.card ≤ B.labels.card) ∧
      ∀ I, G.Packing k I → I.card = B.labels.card →
        (∑ e ∈ B.labels, c e) ≤ ∑ e ∈ I, c e :=
  G.packing_min_cost c B.blocks.packing h

theorem Packed.max_weight (w : E → ℝ) (h : B.Optimal (weightScore w)) :
    ∀ I, G.Packing k I → (∑ e ∈ I, w e) ≤ ∑ e ∈ B.labels, w e :=
  G.packing_max_weight w B.blocks.packing h

end LGraph
end GraphicMI
