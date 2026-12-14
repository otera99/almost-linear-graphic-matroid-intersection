module

public import GraphicMI.SequentialStream

/-!
# Sampling time on a single sequential coin stream

The cost of a trial may inspect its full unread suffix. Independence
of that suffix from previous failures suffices even when the cost of
generating a tape is not a function of the generated tape's values.
-/

@[expose] public section

namespace GraphicMI.PrefixSampler

open WordRAM MeasureTheory Restart
open scoped ENNReal

variable {α β : Type*} [Fintype α] [Nonempty α] (P : PrefixSampler α)

/-- Physical position after n reads. -/
noncomputable def offset (ω : Bits) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (P.packet ((P.rest^[i]) ω)).1

theorem offset_eq (ω : Bits) (n : ℕ) :
    (P.rest^[n]) ω = skipBits (P.offset ω n) ω := by
  induction n with
  | zero => funext i; simp [offset, skipBits]
  | succ n ih =>
    rw [Function.iterate_succ_apply', rest]
    funext j
    simp only [offset, Finset.sum_range_succ, skipBits, Nat.add_assoc]
    exact congrFun ih _

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem stream_offsets :
    ∀ᵐ ω ∂coins, ∀ i, ∃ q, P.read (skipBits (P.offset ω i) ω) = some (q,P.stream ω i) ∧
      P.offset ω (i+1) = P.offset ω i + q := by
  filter_upwards [P.stream_reads] with ω hω
  intro i
  obtain ⟨q,hq⟩ := hω i
  rw [← P.offset_eq]
  exact ⟨q,hq,by simp only [offset,Finset.sum_range_succ,P.packet_read hq]⟩

variable (attempt : α → Option β)

/-- The event that n consecutive generated tapes were rejected. -/
noncomputable def reached (n : ℕ) : Set Bits := P.stream ⁻¹' pending attempt n

theorem measurable_reached (n : ℕ) :
    MeasurableSet (P.reached attempt n) :=
  (measurableSet_pending attempt (Set.toFinite _).measurableSet n).preimage P.measurable_stream

/-- Conditional suffix law, without dividing by a possibly zero probability. -/
theorem suffix_law (n : ℕ) :
    (coins.restrict (P.reached attempt n)).map (P.rest^[n]) =
      uniform α {x | attempt x = none} ^ n • coins := by
  induction n with
  | zero =>
    have h : P.reached attempt 0 = Set.univ := Set.eq_univ_of_forall fun _ => rfl
    simp [h]
  | succ n ih =>
    let A := {x | attempt x = none}
    apply Measure.ext
    intro S hs
    let T := {ω | P.value ω ∈ A ∧ P.rest ω ∈ S}
    have ht : MeasurableSet T :=
      (A.toFinite.measurableSet.preimage P.measurable_value).inter (hs.preimage P.measurable_rest)
    have he : (P.rest^[n+1]) ⁻¹' S ∩ P.reached attempt (n+1) =
        (P.rest^[n]) ⁻¹' T ∩ P.reached attempt n := by
      ext ω
      simp only [reached, pending, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        T, A, run_none, Nat.forall_lt_succ_right, Function.iterate_succ_apply', stream]
      tauto
    rw [Measure.map_apply (P.measurable_rest.iterate _) hs,
      Measure.restrict_apply (hs.preimage (P.measurable_rest.iterate _)), he,
      ← Measure.restrict_apply (ht.preimage (P.measurable_rest.iterate _)),
      ← Measure.map_apply (P.measurable_rest.iterate _) ht, ih,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      show coins T = _ from P.joint A hs, pow_succ, mul_assoc]

/-- Charge the actual cost of each reached trial, including its rejection
sampling loops, at the offset where it starts. -/
noncomputable def totalCost (cost : Bits → ℝ≥0∞) (ω : Bits) : ℝ≥0∞ :=
  ∑' n, (P.reached attempt n).indicator (fun σ => cost ((P.rest^[n]) σ)) ω

theorem expected_totalCost {cost : Bits → ℝ≥0∞} (hc : Measurable cost) :
    (∫⁻ ω, P.totalCost attempt cost ω ∂coins) =
      (1 - uniform α {x | attempt x = none})⁻¹ * ∫⁻ ω, cost ω ∂coins := by
  unfold totalCost
  rw [lintegral_tsum, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
  · apply tsum_congr
    intro n
    rw [lintegral_indicator (P.measurable_reached attempt n),
      ← lintegral_map hc (P.measurable_rest.iterate _), P.suffix_law,
      lintegral_smul_measure, smul_eq_mul]
  · exact fun n => ((hc.comp (P.measurable_rest.iterate n)).indicator
      (P.measurable_reached attempt n)).aemeasurable

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem totalCost_first (cost : Bits → ℝ≥0∞) {ω : Bits} (h : attempt (P.value ω) ≠ none) :
    P.totalCost attempt cost ω = cost ω := by
  rw [totalCost, tsum_eq_single 0]
  · rw [Set.indicator_of_mem (show ω ∈ P.reached attempt 0 from rfl)]
    rfl
  · intro n hn
    exact Set.indicator_of_notMem (fun hp : ω ∈ P.reached attempt n =>
      h ((run_none attempt (P.stream ω) n).mp hp 0 (Nat.pos_of_ne_zero hn))) _

variable {attempt} {valid : β → Prop} {M : ℕ}

theorem restart_termination (h : Guarantee attempt valid M) :
    ∀ᵐ ω ∂coins, ∃ n x, run attempt (P.stream ω) n = some x ∧ valid x := by
  have ha : ∀ᵐ τ ∂coins.map P.stream, ∃ n x, run attempt τ n = some x ∧ valid x := by
    rw [P.stream_law]
    apply h.almostSure.mono
    rintro τ ⟨n,x,hx⟩
    exact ⟨n,x,hx,h.correct τ n x hx⟩
  exact ae_of_ae_map P.measurable_stream.aemeasurable ha

theorem restart_tail (h : Guarantee attempt valid M) (n : ℕ) :
    coins (P.reached attempt n) ≤ (M : ℝ≥0∞)⁻¹ ^ n := by
  rw [reached, ← Measure.map_apply P.measurable_stream
    (measurableSet_pending attempt (Set.toFinite _).measurableSet n), P.stream_law]
  exact h.probability n

theorem restart_reject (h : Guarantee attempt valid M) :
    uniform α {x | attempt x = none} ≤ (M : ℝ≥0∞)⁻¹ := by
  have hp := h.probability 1
  rwa [tail attempt (Set.toFinite _).measurableSet, pow_one, pow_one] at hp

theorem restart_expected (h : Guarantee attempt valid M) (hM : 2 ≤ M)
    {cost : Bits → ℝ≥0∞} (hc : Measurable cost) :
    (∫⁻ ω, P.totalCost attempt cost ω ∂coins) ≤ 2 * ∫⁻ ω, cost ω ∂coins := by
  rw [P.expected_totalCost attempt hc]
  apply mul_le_mul_left
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_geometric_two]
  have hp : uniform α {x | attempt x = none} ≤ 2⁻¹ :=
    (restart_reject h).trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast hM))
  exact tsum_le_tsum fun n => pow_le_pow_left₀ bot_le hp n

theorem restart_cost_tail (h : Guarantee attempt valid M) (cost : Bits → ℝ≥0∞) (T : ℝ≥0∞) :
    coins {ω | T < P.totalCost attempt cost ω} ≤ (M : ℝ≥0∞)⁻¹ + coins {ω | T < cost ω} := by
  have hsub : {ω | T < P.totalCost attempt cost ω} ⊆
      (P.value ⁻¹' {x | attempt x = none}) ∪ {ω | T < cost ω} := by
    intro ω ht
    by_cases hf : attempt (P.value ω) = none
    · exact Or.inl hf
    · exact Or.inr (show T < cost ω by rwa [← P.totalCost_first attempt cost hf])
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  rw [← Measure.map_apply P.measurable_value (Set.toFinite _).measurableSet, P.value_law]
  exact restart_reject h

end GraphicMI.PrefixSampler
