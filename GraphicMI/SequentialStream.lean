module

public import GraphicMI.PrefixSampler

/-!
# Repeated prefix samplers on one sequential bit stream

Successive draws begin at the actual end of the previous read. The
resulting sequence has the independent product law, even when each
individual draw consumes a random number of bits. The fallback on a
divergent read is unused almost surely.
-/

@[expose] public section

namespace GraphicMI.PrefixSampler

open WordRAM MeasureTheory Restart

variable {α : Type*} [Fintype α] [Nonempty α] (P : PrefixSampler α)

noncomputable def packet (ω : Bits) : ℕ × α :=
  (P.read ω).getD (0, Classical.choice (inferInstance : Nonempty α))

noncomputable def value (ω : Bits) := (P.packet ω).2
noncomputable def rest (ω : Bits) := skipBits (P.packet ω).1 ω

theorem packet_read {ω : Bits} {q : ℕ} {x : α} (h : P.read ω = some (q,x)) :
    P.packet ω = (q,x) := by simp [packet, h]

omit [Nonempty α] in
theorem measurable_none : MeasurableSet {ω | P.read ω = none} := by
  have he : {ω | P.read ω = none} = (⋃ x, event P.read x)ᶜ := by
    ext ω
    cases h : P.read ω with
    | none => simp [h, event]
    | some p =>
      simp [h, event]
      exact ⟨p.2,p.1,rfl⟩
  rw [he]
  exact (MeasurableSet.iUnion (measurable_event P.determined)).compl

variable [MeasurableSpace α]

theorem measurable_packet : Measurable P.packet := by
  classical
  apply measurable_to_countable'
  rintro ⟨q,x⟩
  let d : ℕ × α := (0, Classical.choice (inferInstance : Nonempty α))
  by_cases he : d = (q,x)
  · have heq : P.packet ⁻¹' {(q,x)} = {ω | P.read ω = none} ∪ {ω | P.read ω = some (q,x)} := by
      ext ω
      cases h : P.read ω <;> simp [packet, h, show (0, _) = (q,x) from he]
    rw [heq]
    exact P.measurable_none.union (measurable_fiber P.determined q x)
  · have heq : P.packet ⁻¹' {(q,x)} = {ω | P.read ω = some (q,x)} := by
      ext ω
      cases h : P.read ω <;> simp only [packet, h, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Option.getD, reduceCtorEq, Option.some.injEq]
      exact iff_false_intro he
    rw [heq]
    exact measurable_fiber P.determined q x

theorem measurable_value : Measurable P.value := P.measurable_packet.snd

theorem measurable_rest : Measurable P.rest := by
  intro S hs
  have he : P.rest ⁻¹' S = ⋃ q : ℕ,
      ((fun ω => (P.packet ω).1) ⁻¹' {q}) ∩ (skipBits q ⁻¹' S) := by
    ext ω
    simp [rest]
  rw [he]
  exact MeasurableSet.iUnion fun q => ((measurableSet_singleton _).preimage
    P.measurable_packet.fst).inter (hs.preimage (measurable_skipBits q))

variable [MeasurableSingletonClass α]

theorem joint_singleton (x : α) {S : Set Bits} (hs : MeasurableSet S) :
    coins {ω | P.value ω = x ∧ P.rest ω ∈ S} = uniform α {x} * coins S := by
  have he : {ω | P.value ω = x ∧ P.rest ω ∈ S} =ᵐ[coins]
      {ω | ∃ q, P.read ω = some (q,x) ∧ skipBits q ω ∈ S} := by
    filter_upwards [P.done] with ω h
    obtain ⟨q,y,hy⟩ := h
    simp [value,rest,P.packet_read hy,hy]
  rw [measure_congr he, fresh P.determined x hs, P.mass]
  exact congrArg (· * coins S) (Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)).symm

/-- The observed value and the actual suffix are independent. -/
theorem joint (A : Set α) {S : Set Bits} (hs : MeasurableSet S) :
    coins {ω | P.value ω ∈ A ∧ P.rest ω ∈ S} = uniform α A * coins S := by
  classical
  let I := A.toFinite.toFinset
  let F := fun x : α => {ω | P.value ω = x ∧ P.rest ω ∈ S}
  have he : {ω | P.value ω ∈ A ∧ P.rest ω ∈ S} = ⋃ x ∈ I, F x := by
    ext ω
    simp [F, I]
  have hd : (I : Set α).PairwiseDisjoint F :=
    fun _ _ _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (ha.1.symm.trans hb.1)
  have hm (x : α) (_ : x ∈ I) : MeasurableSet (F x) :=
    ((measurableSet_singleton x).preimage P.measurable_value).inter (hs.preimage P.measurable_rest)
  rw [he, measure_biUnion_finset hd hm, Finset.sum_congr rfl (fun x _ => P.joint_singleton x hs),
    ← Finset.sum_mul, sum_measure_singleton]
  simp [I]

theorem rest_law : coins.map P.rest = coins := by
  apply Measure.ext
  intro S hs
  rw [Measure.map_apply P.measurable_rest hs]
  change coins {ω | P.rest ω ∈ S} = coins S
  simpa using P.joint Set.univ hs

theorem value_law : coins.map P.value = uniform α := by
  apply Measure.ext
  intro S hs
  rw [Measure.map_apply P.measurable_value hs]
  change coins {ω | P.value ω ∈ S} = uniform α S
  simpa using P.joint S MeasurableSet.univ

noncomputable def stream (ω : Bits) (i : ℕ) := P.value ((P.rest^[i]) ω)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem stream_succ (ω : Bits) (i : ℕ) : P.stream ω (i+1) = P.stream (P.rest ω) i := by
  rw [stream, Function.iterate_succ_apply, stream]

omit [MeasurableSingletonClass α] in
theorem measurable_stream : Measurable P.stream :=
  measurable_pi_iff.mpr (fun i => P.measurable_value.comp (P.measurable_rest.iterate i))

theorem prefix_law (n : ℕ) (t : ℕ → Set α) :
    coins {ω | ∀ i < n, P.stream ω i ∈ t i} =
      ∏ i ∈ Finset.range n, uniform α (t i) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    let S := {ω | ∀ i < n, P.stream ω i ∈ t (i+1)}
    have hs : MeasurableSet S := by
      simp only [S, Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
        ((t (i+1)).toFinite.measurableSet).preimage
          ((measurable_pi_iff.mp P.measurable_stream) i)))
    have he : {ω | ∀ i < n+1, P.stream ω i ∈ t i} =
        {ω | P.value ω ∈ t 0 ∧ P.rest ω ∈ S} := by
      ext ω
      constructor
      · intro h
        exact ⟨h 0 (Nat.succ_pos _),fun i hi => P.stream_succ ω i ▸ h (i+1) (Nat.succ_lt_succ hi)⟩
      · rintro ⟨h0,hn⟩ (_|i) hi
        · exact h0
        · rw [stream_succ]
          exact hn i (Nat.lt_of_succ_lt_succ hi)
    rw [he, P.joint _ hs, show coins S = _ from ih (fun i => t (i+1)),
      Finset.prod_range_succ', mul_comm]

/-- Exact iid law of the stream obtained by advancing the sequential bit position. -/
theorem stream_law : coins.map P.stream = iid (uniform α) := by
  apply Measure.eq_infinitePi
  intro s t ht
  let n := s.sup id + 1
  let A := fun i => if i ∈ s then t i else Set.univ
  have hsub : s ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have he : P.stream ⁻¹' Set.pi (s : Set ℕ) t = {ω | ∀ i < n, P.stream ω i ∈ A i} := by
    ext ω
    constructor
    · intro h i _
      unfold A
      split
      · exact h i ‹_›
      · trivial
    · intro h i hi
      simpa [A, show i ∈ s from hi] using h i (Finset.mem_range.mp (hsub hi))
  rw [Measure.map_apply P.measurable_stream
    (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), he, prefix_law]
  rw [← Finset.prod_subset hsub (f := fun i => uniform α (A i))
    (by intro i _ hi; simp [A,hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [A,hi]

theorem iterate_law (i : ℕ) : coins.map (P.rest^[i]) = coins := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ, ← Measure.map_map (P.measurable_rest.iterate i) P.measurable_rest,
      P.rest_law, ih]

/-- Almost every infinite stream realizes all its reads at finite positions. -/
theorem stream_reads :
    ∀ᵐ ω ∂coins, ∀ i, ∃ q, P.read ((P.rest^[i]) ω) = some (q,P.stream ω i) := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ ω ∂coins.map (P.rest^[i]), ∃ q x, P.read ω = some (q,x) := by
    rw [P.iterate_law]
    exact P.done
  filter_upwards [ae_of_ae_map (P.measurable_rest.iterate i).aemeasurable h] with ω hω
  obtain ⟨q,x,hx⟩ := hω
  exact ⟨q, by rw [stream,value,P.packet_read hx]; exact hx⟩

end GraphicMI.PrefixSampler
