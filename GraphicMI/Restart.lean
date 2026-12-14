module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Independent restarts until verification succeeds

A single sample includes all randomness of one attempt. The cost charged
for that sample may depend on its outcome. A fresh sample is independent
of earlier rejections, which gives the expected cumulative cost formula
even for attempts with variable running time.
-/

@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace GraphicMI.Restart

variable {Ω β : Type*} (attempt : Ω → Option β)

/-- Run up to `n` trials, keeping the first answer that passes verification. -/
def run (τ : ℕ → Ω) : ℕ → Option β
  | 0 => none
  | n+1 => match run τ n with
    | none => attempt (τ n)
    | some x => some x

theorem run_succ (τ : ℕ → Ω) (n : ℕ) :
    run attempt τ (n + 1) = (run attempt τ n).or (attempt (τ n)) := by
  rw [run]
  cases run attempt τ n <;> rfl

theorem run_none (τ : ℕ → Ω) (n : ℕ) :
    run attempt τ n = none ↔ ∀ i < n, attempt (τ i) = none := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run_succ, Option.or_eq_none_iff, ih, Nat.forall_lt_succ_right]

theorem run_some (τ : ℕ → Ω) {n : ℕ} {x : β} (hx : run attempt τ n = some x) :
    ∃ i < n, attempt (τ i) = some x := by
  induction n with
  | zero => simp [run] at hx
  | succ n ih =>
    rw [run_succ, Option.or_eq_some_iff] at hx
    rcases hx with h | ⟨_, h⟩
    · obtain ⟨i, hi, ha⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, ha⟩
    · exact ⟨n, Nat.lt_succ_self n, h⟩

theorem run_stable (τ : ℕ → Ω) {n m : ℕ} {x : β} (hx : run attempt τ n = some x)
    (hm : n ≤ m) : run attempt τ m = some x := by
  induction m, hm using Nat.le_induction with
  | base => exact hx
  | succ m _ ih => rw [run_succ, ih]; rfl

/-- Trials are indexed from zero. Trial `n` is reached precisely when all
`n` preceding trials failed. -/
def pending (n : ℕ) : Set (ℕ → Ω) := {τ | run attempt τ n = none}

theorem pending_pi (n : ℕ) :
    pending attempt n = (Finset.range n : Set ℕ).pi (fun _ => {x | attempt x = none}) := by
  ext τ
  simp [pending, run_none, Set.mem_pi]

/-- Total cost, charging for every attempt through the first success. -/
noncomputable def total (cost : Ω → ℝ≥0∞) (τ : ℕ → Ω) : ℝ≥0∞ :=
  ∑' n, (pending attempt n).indicator (fun σ => cost (σ n)) τ

theorem total_first_success (cost : Ω → ℝ≥0∞) (τ : ℕ → Ω) (h : attempt (τ 0) ≠ none) :
    total attempt cost τ = cost (τ 0) := by
  unfold total
  rw [tsum_eq_single 0]
  · rw [Set.indicator_of_mem (show τ ∈ pending attempt 0 from rfl)]
  · intro i hi
    apply Set.indicator_of_notMem
    exact fun hmem => h ((run_none attempt τ i).mp hmem 0 (Nat.pos_of_ne_zero hi))

section IID

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The product measure of the sequence of independent attempts. -/
noncomputable abbrev iid (μ : Measure Ω) [IsProbabilityMeasure μ] : Measure (ℕ → Ω) :=
  Measure.infinitePi (fun _ => μ)

theorem measurableSet_pending (h : MeasurableSet {x | attempt x = none}) (n : ℕ) :
    MeasurableSet (pending attempt n) := by
  rw [pending_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => h)

theorem tail (h : MeasurableSet {x | attempt x = none}) (n : ℕ) :
    iid μ (pending attempt n) = μ {x | attempt x = none} ^ n := by
  rw [pending_pi, iid, Measure.infinitePi_pi _ (fun _ _ => h)]
  simp

/-- Conditioned on reaching trial `n`, the next sample is fresh. We
state the unnormalized identity to include events of probability zero. -/
theorem next_sample (h : MeasurableSet {x | attempt x = none}) (n : ℕ) :
    ((iid μ).restrict (pending attempt n)).map (fun τ => τ n) =
      μ {x | attempt x = none} ^ n • μ := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply n) hs,
    Measure.restrict_apply (hs.preimage (measurable_pi_apply n)), smul_apply,
    smul_eq_mul]
  let t : ℕ → Set Ω := fun i => if i = n then s else {x | attempt x = none}
  have ht (i : ℕ) : MeasurableSet (t i) := by
    unfold t
    split <;> assumption
  have heq : (fun τ : ℕ → Ω => τ n) ⁻¹' s ∩ pending attempt n =
      (Finset.range (n + 1) : Set ℕ).pi t := by
    ext τ
    simp only [pending, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, run_none,
      Set.mem_pi, Finset.mem_coe, Finset.mem_range, Nat.forall_lt_succ_right]
    constructor
    · rintro ⟨hn, ha⟩
      exact ⟨fun i hi => by simpa [t, hi.ne] using ha i hi, by simpa [t] using hn⟩
    · rintro ⟨ha, hn⟩
      exact ⟨by simpa [t] using hn, fun i hi => by simpa [t, hi.ne] using ha i hi⟩
  rw [heq, iid, Measure.infinitePi_pi _ (fun i _ => ht i), Finset.prod_range_succ]
  congr 1
  · convert Finset.prod_const (s := Finset.range n) (μ {x | attempt x = none}) using 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [t, (Finset.mem_range.mp hi).ne]
    · simp
  · simp [t]

/-- Exact expected cost, allowing both an infinite mean and dependence
between the cost of a trial and its own acceptance decision. -/
theorem expected_total (h : MeasurableSet {x | attempt x = none})
    {cost : Ω → ℝ≥0∞} (hc : Measurable cost) :
    (∫⁻ τ, total attempt cost τ ∂iid μ) =
      (1 - μ {x | attempt x = none})⁻¹ * ∫⁻ x, cost x ∂μ := by
  unfold total
  rw [lintegral_tsum, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
  · apply tsum_congr
    intro i
    rw [lintegral_indicator (measurableSet_pending attempt h i),
      ← lintegral_map hc (measurable_pi_apply i), next_sample attempt h,
      lintegral_smul_measure, smul_eq_mul]
  · intro i
    exact ((hc.comp (measurable_pi_apply i)).indicator
      (measurableSet_pending attempt h i)).aemeasurable

theorem expected_total_le (h : MeasurableSet {x | attempt x = none})
    (hp : μ {x | attempt x = none} ≤ 2⁻¹)
    {cost : Ω → ℝ≥0∞} (hc : Measurable cost) :
    (∫⁻ τ, total attempt cost τ ∂iid μ) ≤ 2 * ∫⁻ x, cost x ∂μ := by
  rw [expected_total attempt h hc]
  apply mul_le_mul_left
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_geometric_two]
  exact tsum_le_tsum (fun i => pow_le_pow_left₀ bot_le hp i)

theorem expected_attempts (h : MeasurableSet {x | attempt x = none})
    (hp : μ {x | attempt x = none} ≤ 2⁻¹) :
    (∫⁻ τ, total attempt (fun _ => 1) τ ∂iid μ) ≤ 2 := by
  simpa using expected_total_le attempt h hp (measurable_const (a := (1 : ℝ≥0∞)))

theorem terminates (h : MeasurableSet {x | attempt x = none})
    (hp : μ {x | attempt x = none} < 1) :
    ∀ᵐ τ ∂iid μ, ∃ n x, run attempt τ n = some x := by
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
    (Eventually.of_forall (fun n => ?_))) bot_le
  rw [← tail attempt h]
  apply measure_mono
  intro τ hτ
  change run attempt τ n = none
  cases hx : run attempt τ n with
  | none => rfl
  | some x => exact False.elim (hτ ⟨n, x, hx⟩)

/-- If the first attempt is within budget and succeeds, the entire run
is within budget. No independence between these two events is required. -/
theorem total_tail (h : MeasurableSet {x | attempt x = none})
    {cost : Ω → ℝ≥0∞} (hc : Measurable cost) (T : ℝ≥0∞) :
    iid μ {τ | T < total attempt cost τ} ≤
      μ {x | attempt x = none} + μ {x | T < cost x} := by
  have hm := measurableSet_lt (measurable_const (a := T)) hc
  have hsub : {τ | T < total attempt cost τ} ⊆
      (fun τ : ℕ → Ω => τ 0) ⁻¹' ({x | attempt x = none} ∪ {x | T < cost x}) := by
    intro τ ht
    by_cases hf : attempt (τ 0) = none
    · exact Or.inl hf
    · exact Or.inr (show T < cost (τ 0) by rwa [← total_first_success attempt cost τ hf])
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_pi_apply 0) (h.union hm), iid, Measure.infinitePi_map_eval]
  exact measure_union_le _ _

end IID

section Finite

variable [Fintype Ω]

/-- On finite tapes, counting failed prefixes gives the same geometric
tail as the infinite product measure. This includes the empty prefix. -/
theorem failed_prefixes (n : ℕ) :
    (Finset.univ.filter (fun τ : Fin n → Ω => ∀ i, attempt (τ i) = none)).card =
      (Finset.univ.filter (fun x => attempt x = none)).card ^ n := by
  let e : {τ : Fin n → Ω // ∀ i, attempt (τ i) = none} ≃
      (Fin n → {x // attempt x = none}) :=
    Equiv.subtypePiEquivPi (α := Fin n) (β := fun _ => Ω) (p := fun _ x => attempt x = none)
  simpa only [Fintype.card_fun, Fintype.card_subtype, Fintype.card_fin]
    using Fintype.card_congr e

theorem failed_prefixes_bound {M : ℕ}
    (hp : (Finset.univ.filter (fun x => attempt x = none)).card * M ≤ Fintype.card Ω)
    (n : ℕ) :
    (Finset.univ.filter (fun τ : Fin n → Ω => ∀ i, attempt (τ i) = none)).card *
      M ^ n ≤ Fintype.card (Fin n → Ω) := by
  rw [failed_prefixes, ← mul_pow, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left hp _

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

noncomputable def uniform (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : Measure Ω :=
  Measure.uniformOfFinset Finset.univ

instance uniform_probability [Nonempty Ω] : IsProbabilityMeasure (uniform Ω) := by
  refine ⟨?_⟩
  rw [uniform, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, Fintype.card_ne_zero]

theorem uniform_reject [Nonempty Ω] {M : ℕ}
    (hp : (Finset.univ.filter (fun x => attempt x = none)).card * M ≤ Fintype.card Ω) :
    uniform Ω {x | attempt x = none} ≤ (M : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniform, Measure.uniformOfFinset_apply, Finset.card_univ,
    ENNReal.le_inv_iff_mul_le, ← ENNReal.mul_div_right_comm,
    ENNReal.div_le_iff (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]
  norm_cast
  convert hp using 3
  ext x
  simp

variable [Nonempty Ω]

/-- Las Vegas guarantees for any finite distribution sampled uniformly.
The stage count and total cost are defined on an actual infinite
sequence of independent samples. -/
structure Guarantee (valid : β → Prop) (M : ℕ) : Prop where
  correct : ∀ τ n x, run attempt τ n = some x → valid x
  counts : ∀ n : ℕ,
    (Finset.univ.filter (fun τ : Fin n → Ω => ∀ i, attempt (τ i) = none)).card *
      M ^ n ≤ Fintype.card (Fin n → Ω)
  probability : ∀ n : ℕ, iid (uniform Ω) (pending attempt n) ≤ (M : ℝ≥0∞)⁻¹ ^ n
  almostSure : ∀ᵐ τ ∂iid (uniform Ω), ∃ n x, run attempt τ n = some x
  attempts : (∫⁻ τ, total attempt (fun _ => 1) τ ∂iid (uniform Ω)) ≤ 2
  expectedCost : ∀ cost : Ω → ℝ≥0∞,
    (∫⁻ τ, total attempt cost τ ∂iid (uniform Ω)) ≤ 2 * ∫⁻ x, cost x ∂uniform Ω
  costTail : ∀ (cost : Ω → ℝ≥0∞) T,
    iid (uniform Ω) {τ | T < total attempt cost τ} ≤
      (M : ℝ≥0∞)⁻¹ + uniform Ω {x | T < cost x}

theorem guarantee (valid : β → Prop) {M : ℕ} (hM : 2 ≤ M)
    (hex : ∀ ω x, attempt ω = some x → valid x)
    (hp : (Finset.univ.filter (fun x => attempt x = none)).card * M ≤ Fintype.card Ω) :
    Guarantee attempt valid M := by
  have h : MeasurableSet {x | attempt x = none} := (Set.toFinite _).measurableSet
  have hp' := uniform_reject attempt hp
  have hhalf : uniform Ω {x | attempt x = none} ≤ 2⁻¹ :=
    hp'.trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast hM))
  refine ⟨?_, failed_prefixes_bound attempt hp, ?_,
    terminates attempt h (hhalf.trans_lt (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)),
    expected_attempts attempt h hhalf, ?_, ?_⟩
  · intro τ n x hx
    obtain ⟨i, _, hi⟩ := run_some attempt τ hx
    exact hex _ _ hi
  · intro n
    rw [tail attempt h]
    exact pow_le_pow_left₀ bot_le hp' n
  · intro cost
    exact expected_total_le attempt h hhalf (measurable_of_countable cost)
  · intro cost T
    exact (total_tail attempt h (measurable_of_countable cost) T).trans (add_le_add_left hp' _)

end Finite

end GraphicMI.Restart
