module

public import GraphicMI.Sampling

/-!
# Restart directly on the adaptive prefix reader

The reader need not have uniform outputs, and the time spent sampling
may be correlated with its output. On rejection the retry starts at
the actual ending offset. Only the rejected fiber needs to be measured.
-/

@[expose] public section

namespace GraphicMI.Sampling

open MeasureTheory WordRAM Filter
open scoped ENNReal

structure Attempt (β : Type*) where
  read : Bits → Option (ℕ × Option β)
  determined : PrefixDetermined read
  done : ∀ᵐ ω ∂coins, ∃ q x, read ω = some (q,x)

namespace Attempt

variable {β : Type*} (A : Attempt β)

def failed := PrefixSampler.event A.read none

theorem measurable_failed : MeasurableSet A.failed :=
  PrefixSampler.measurable_event A.determined _

def rest (ω : Bits) : Bits :=
  match A.read ω with
  | some (q,none) => skipBits q ω
  | _ => ω

theorem rest_of_failure {ω : Bits} {q : ℕ} (h : A.read ω = some (q,none)) :
    A.rest ω = skipBits q ω := by simp [rest,h]

theorem residual_event (S : Set Bits) :
    A.rest ⁻¹' S ∩ A.failed = {ω | ∃ q, A.read ω = some (q,none) ∧ skipBits q ω ∈ S} := by
  ext ω
  constructor
  · rintro ⟨hs,q,hq⟩
    exact ⟨q,hq,by rwa [← A.rest_of_failure hq]⟩
  · rintro ⟨q,hq,hs⟩
    exact ⟨show A.rest ω ∈ S by rwa [A.rest_of_failure hq],q,hq⟩

theorem measurable_rest : Measurable A.rest := by
  intro S hs
  have he : A.rest ⁻¹' S = (A.rest ⁻¹' S ∩ A.failed) ∪ (S \ A.failed) := by
    ext ω
    by_cases h : ω ∈ A.failed
    · simp [h]
    · have hr : A.rest ω = ω := by
        unfold rest
        split
        next q hq => exact (h ⟨q,hq⟩).elim
        next => rfl
      simp [h,hr]
  rw [he,A.residual_event,Set.ofPred_exists]
  exact (MeasurableSet.iUnion fun q => (PrefixSampler.measurable_fiber A.determined q none).inter
    (hs.preimage (measurable_skipBits q))).union (hs.diff A.measurable_failed)

def pending (n : ℕ) : Set Bits := {ω | ∀ i < n, (A.rest^[i]) ω ∈ A.failed}

theorem pending_succ (n : ℕ) :
    A.pending (n+1) = (A.rest^[n]) ⁻¹' A.failed ∩ A.pending n := by
  ext ω
  simp only [pending,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,
    Nat.forall_lt_succ_right,and_comm]

theorem measurable_pending (n : ℕ) : MeasurableSet (A.pending n) := by
  induction n with
  | zero => simp [pending]
  | succ n ih =>
    rw [pending_succ]
    exact (A.measurable_failed.preimage (A.measurable_rest.iterate n)).inter ih

/-- The unread suffix after n rejected trials still has the fair-coin law. -/
theorem suffix_law (n : ℕ) :
    (coins.restrict (A.pending n)).map (A.rest^[n]) = coins A.failed ^ n • coins := by
  induction n with
  | zero => simp [pending]
  | succ n ih =>
    apply Measure.ext
    intro S hs
    let T := A.rest ⁻¹' S ∩ A.failed
    have ht : MeasurableSet T := (hs.preimage A.measurable_rest).inter A.measurable_failed
    have he : (A.rest^[n+1]) ⁻¹' S ∩ A.pending (n+1) =
        (A.rest^[n]) ⁻¹' T ∩ A.pending n := by
      ext ω
      simp only [pending_succ,T,Set.mem_inter_iff,Set.mem_preimage,Function.iterate_succ_apply',
        and_assoc]
    have hf : coins T = coins A.failed * coins S := by
      unfold T
      rw [A.residual_event]
      exact PrefixSampler.fresh A.determined none hs
    rw [Measure.map_apply (A.measurable_rest.iterate _) hs,
      Measure.restrict_apply (hs.preimage (A.measurable_rest.iterate _)),he,
      ← Measure.restrict_apply (ht.preimage (A.measurable_rest.iterate _)),
      ← Measure.map_apply (A.measurable_rest.iterate _) ht,ih,
      smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,hf,pow_succ,mul_assoc]

theorem tail (n : ℕ) : coins (A.pending n) = coins A.failed ^ n := by
  have h := congrArg (fun μ : Measure Bits => μ Set.univ) (A.suffix_law n)
  simpa [Measure.map_apply (A.measurable_rest.iterate n) MeasurableSet.univ] using h

/-- The physical read at the first successful trial. The index n is the
number of rejected attempts strictly before this trial. -/
def succeeds (ω : Bits) : Prop :=
  ∃ n q x, ω ∈ A.pending n ∧ A.read ((A.rest^[n]) ω) = some (q,some x)

theorem terminates (hp : coins A.failed < 1) :
    ∀ᵐ ω ∂coins, A.succeeds ω := by
  have all : ∀ᵐ ω ∂coins, ∀ i, ω ∈ A.pending i →
      ∃ q x, A.read ((A.rest^[i]) ω) = some (q,x) := by
    rw [ae_all_iff]
    intro i
    rw [← ae_restrict_iff' (A.measurable_pending i)]
    have hd : ∀ᵐ σ ∂(coins.restrict (A.pending i)).map (A.rest^[i]),
        ∃ q x, A.read σ = some (q,x) := by
      rw [A.suffix_law]
      exact Measure.ae_smul_measure A.done _
    exact ae_of_ae_map (A.measurable_rest.iterate i).aemeasurable hd
  have stop : ∀ᵐ ω ∂coins, ¬ ∀ n, ω ∈ A.pending n := by
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
      (Eventually.of_forall (fun n => ?_))) bot_le
    rw [← A.tail n]
    exact measure_mono fun _ h => not_not.mp h n
  filter_upwards [all,stop] with ω hall hstop
  by_contra hn
  apply hstop
  intro n
  induction n with
  | zero => simp [pending]
  | succ n ih =>
    rw [pending_succ]
    obtain ⟨q,x,hq⟩ := hall n ih
    cases x with
    | none => exact ⟨⟨q,hq⟩,ih⟩
    | some x => exact (hn ⟨n,q,x,ih,hq⟩).elim

noncomputable def total (c : Cost) (ω : Bits) : ℝ≥0∞ :=
  ∑' i, (A.pending i).indicator (fun σ => c ((A.rest^[i]) σ)) ω

theorem total_first (c : Cost) {ω : Bits} (h : ω ∉ A.failed) :
    A.total c ω = c ω := by
  rw [total,tsum_eq_single 0]
  · rw [Set.indicator_of_mem (show ω ∈ A.pending 0 by simp [pending])]
    rfl
  · intro i hi
    exact Set.indicator_of_notMem (fun hp : ω ∈ A.pending i =>
      h (hp 0 (Nat.pos_of_ne_zero hi))) _

theorem expected {c : Cost} (hc : Measurable c) (hp : coins A.failed ≤ 2⁻¹) :
    (∫⁻ ω, A.total c ω ∂coins) ≤ 2 * ∫⁻ ω, c ω ∂coins := by
  unfold total
  rw [lintegral_tsum, ← ENNReal.tsum_geometric_two, ← ENNReal.tsum_mul_right]
  · apply tsum_le_tsum
    intro i
    dsimp only
    rw [lintegral_indicator (A.measurable_pending i),
      ← lintegral_map hc (A.measurable_rest.iterate _),A.suffix_law,
      lintegral_smul_measure,smul_eq_mul]
    exact mul_le_mul_left (pow_le_pow_left₀ bot_le hp i) _
  · exact fun i => ((hc.comp (A.measurable_rest.iterate i)).indicator
      (A.measurable_pending i)).aemeasurable

theorem total_tail (c : Cost) (t : ℝ≥0∞) :
    coins {ω | t < A.total c ω} ≤ coins A.failed + coins {ω | t < c ω} := by
  refine (measure_mono ?_).trans (measure_union_le A.failed {ω | t < c ω})
  intro ω hw
  by_cases h : ω ∈ A.failed
  · exact .inl h
  · exact .inr (show t < c ω by rwa [← A.total_first c h])

/-- Uniform deterministic overhead T can be charged to every trial. -/
theorem bound {c : Cost} {n : ℕ} (hc : Budget c n) {ε : ℝ≥0∞}
    (hp : coins A.failed ≤ ε) (he : ε ≤ 2⁻¹) (T : ℝ≥0∞) :
    let total := A.total (fun ω => T + c ω)
    (∀ᵐ ω ∂coins, A.succeeds ω) ∧ (∀ j, coins (A.pending j) ≤ ε ^ j) ∧
    (∫⁻ ω, total ω ∂coins) ≤ 2 * (T + 50*n) ∧
    ∀ d : ℕ, coins {ω | T + (12*(d:ℝ≥0∞)+26)*n < total ω} ≤ ε + (n:ℝ≥0∞)*2⁻¹ ^ d := by
  have h := hp.trans he
  refine ⟨A.terminates (h.trans_lt ?_),fun j => (A.tail j).le.trans
    (pow_le_pow_left₀ bot_le hp _),
    (A.expected (measurable_const.add hc.measurable) h).trans ?_,fun d => ?_⟩
  · exact ENNReal.inv_lt_one.mpr (by exact_mod_cast one_lt_two)
  · change 2 * (∫⁻ ω, T + c ω ∂coins) ≤ _
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact mul_le_mul_right (add_le_add_right hc.expected _) _
  · refine (A.total_tail _ _).trans (add_le_add hp ((measure_mono ?_).trans (hc.tail d)))
    intro ω hw
    exact lt_of_not_ge fun hle => not_le_of_gt hw (add_le_add (le_refl T) hle)

end Attempt
end GraphicMI.Sampling
