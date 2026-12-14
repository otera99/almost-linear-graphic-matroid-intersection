module

public import GraphicMI.SpanningTrees
public import Mathlib.Probability.ProductMeasure

/-!
# Cost of the deterministic packing queries in binary search

Linearity of expectation and the union bound require no independence
between query costs. For a given search, a single cost can include the
packing computation and the processing of its witness. The per-query
bounds are inputs to these composition results.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GraphicMI.BudgetSearch

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T p : ℝ≥0∞}

noncomputable def cost (time : ℕ → Ω → ℝ≥0∞) : List ℕ → Ω → ℝ≥0∞
  | [], _ => 0
  | i :: is, ω => time i ω + cost time is ω

theorem expected_cost (time : ℕ → Ω → ℝ≥0∞) (qs : List ℕ)
    (h : ∀ i ∈ qs, Measurable (time i) ∧ (∫⁻ ω, time i ω ∂μ) ≤ T) :
    (∫⁻ ω, cost time qs ω ∂μ) ≤ (qs.length : ℝ≥0∞) * T := by
  induction qs with
  | nil => simp [cost]
  | cons i is ih =>
    obtain ⟨hm, he⟩ := h i (List.mem_cons_self ..)
    simp only [cost, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      lintegral_add_left hm]
    rw [add_comm _ T]
    exact add_le_add he (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem cost_tail (time : ℕ → Ω → ℝ≥0∞) (qs : List ℕ)
    (h : ∀ i ∈ qs, μ {ω | T < time i ω} ≤ p) :
    μ {ω | (qs.length : ℝ≥0∞) * T < cost time qs ω} ≤ (qs.length : ℝ≥0∞) * p := by
  induction qs with
  | nil => simp [cost]
  | cons i is ih =>
    have hs : {ω | ((i :: is).length : ℝ≥0∞) * T < cost time (i :: is) ω} ⊆
        {ω | T < time i ω} ∪ {ω | (is.length : ℝ≥0∞) * T < cost time is ω} := by
      intro ω hω
      refine or_iff_not_imp_left.mpr fun hi => ?_
      change (is.length : ℝ≥0∞) * T < cost time is ω
      change ¬T < time i ω at hi
      change ((i :: is).length : ℝ≥0∞) * T < cost time (i :: is) ω at hω
      apply lt_of_not_ge
      intro ht
      apply (not_le_of_gt hω)
      simp only [cost, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm _ T]
      exact add_le_add (le_of_not_gt hi) ht
    refine ((measure_mono hs).trans (measure_union_le _ _)).trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm _ p]
    exact add_le_add (h i (List.mem_cons_self ..))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- A failure exponent larger by one absorbs at most m queries, as in
the proofs of Corollary 28 and Theorem 2. -/
theorem aggregate (time : ℕ → Ω → ℝ≥0∞) (qs : List ℕ) {m c d : ℕ}
    (hq : qs.length ≤ d) (hd : d ≤ m)
    (h : ∀ i ∈ qs, Measurable (time i) ∧
      (∫⁻ ω, time i ω ∂μ) ≤ T ∧ μ {ω | T < time i ω} ≤ ((m : ℝ≥0∞) ^ (c + 1))⁻¹) :
    (∫⁻ ω, cost time qs ω ∂μ) ≤ (d : ℝ≥0∞) * T ∧
      μ {ω | (d : ℝ≥0∞) * T < cost time qs ω} ≤ ((m : ℝ≥0∞) ^ c)⁻¹ := by
  have hT := mul_le_mul_left (show (qs.length : ℝ≥0∞) ≤ d by exact_mod_cast hq) T
  refine ⟨(expected_cost time qs (fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩)).trans hT, ?_⟩
  have hs : {ω | (d : ℝ≥0∞) * T < cost time qs ω} ⊆
      {ω | (qs.length : ℝ≥0∞) * T < cost time qs ω} := fun _ hω => hT.trans_lt hω
  refine ((measure_mono hs).trans (cost_tail time qs (fun i hi => (h i hi).2.2))).trans ?_
  by_cases hm : m = 0
  · have he : qs.length = 0 := by omega
    simp [he]
  refine (mul_le_mul_left (show (qs.length : ℝ≥0∞) ≤ m by exact_mod_cast hq.trans hd) _).trans ?_
  rw [ENNReal.inv_pow, pow_succ', ENNReal.mul_inv_cancel_left
    (by exact_mod_cast hm) (ENNReal.natCast_ne_top _), ENNReal.inv_pow]

theorem depth_le (m : ℕ) : Nat.clog 2 (m + 1) ≤ m :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self

end GraphicMI.BudgetSearch

namespace GraphicMI.LGraph

open BudgetSearch

variable {V E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype V] (G : LGraph V E)
  [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ≥0∞} {c : ℕ}

theorem arboricity_query_cost [DecidableEq V] (hg : G.Loopless) (oracle : ℕ → Finset E)
    (h : ∀ j, 0 < j → j < Fintype.card E → G.MaximumPacking j (oracle j))
    (time : ℕ → Ω → ℝ≥0∞)
    (ht : ∀ i, 0 < i → i < Fintype.card E → Measurable (time i) ∧
      (∫⁻ ω, time i ω ∂μ) ≤ T ∧
      μ {ω | T < time i ω} ≤ ((Fintype.card E : ℝ≥0∞) ^ (c + 1))⁻¹) :
    let qs := (arborRun oracle).queries
    let d := Nat.clog 2 (Fintype.card E)
    (∫⁻ ω, cost time qs ω ∂μ) ≤ (d : ℝ≥0∞) * T ∧
      μ {ω | (d : ℝ≥0∞) * T < cost time qs ω} ≤ ((Fintype.card E : ℝ≥0∞) ^ c)⁻¹ := by
  obtain ⟨_, _, hq, hr⟩ := G.arboricity_of_oracle hg oracle h
  exact aggregate time _ hq ((Nat.clog_mono_right 2 (Nat.le_succ _)).trans (depth_le _))
    (fun i hi => ht i (hr i hi).1 (hr i hi).2)

theorem treePacking_query_cost (hn : 2 ≤ Fintype.card V) (oracle : ℕ → Finset E)
    (h : ∀ j, 0 < j → j ≤ Fintype.card E / (Fintype.card V - 1) →
      G.MaximumPacking j (oracle j)) (time : ℕ → Ω → ℝ≥0∞)
    (ht : ∀ i, 0 < i → i ≤ Fintype.card E / (Fintype.card V - 1) → Measurable (time i) ∧
      (∫⁻ ω, time i ω ∂μ) ≤ T ∧
      μ {ω | T < time i ω} ≤ ((Fintype.card E : ℝ≥0∞) ^ (c + 1))⁻¹) :
    let qs := (treeRun (Fintype.card V) oracle).queries
    let d := Nat.clog 2 (Fintype.card E + 1)
    (∫⁻ ω, cost time qs ω ∂μ) ≤ (d : ℝ≥0∞) * T ∧
      μ {ω | (d : ℝ≥0∞) * T < cost time qs ω} ≤ ((Fintype.card E : ℝ≥0∞) ^ c)⁻¹ := by
  obtain ⟨_, _, hq, hr⟩ := G.treePacking_of_oracle hn oracle h
  exact aggregate time _ hq (depth_le _) (fun i hi => ht i (hr i hi).1 (hr i hi).2)

end GraphicMI.LGraph
