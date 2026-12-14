module

public import GraphicMI.SequentialBatch
public import GraphicMI.Ram.RangeSampler
public import GraphicMI.ScaledAlgorithm
public import GraphicMI.RestartAlgorithm

/-!
# Consecutive random-word samplers for ordinary and scaled trials

The perturbations are read in the supplied enumeration of labels,
then the update choices are read in round order. Each coordinate is
a bounded-integer rejection loop, including for a non-dyadic alphabet.
-/

@[expose] public section

namespace GraphicMI

open WordRAM MeasureTheory Restart
open scoped ENNReal

namespace RangeSampler

variable {w n : ℕ}

/-- Use the smallest dyadic envelope containing the desired range. -/
noncomputable def exactRange (w n : ℕ) (h : Nat.clog 2 n ≤ w) : PrefixSampler (Fin n) :=
  sampler h (Nat.le_pow_clog (by decide) _)

/-- The individual read positions in the sequential stream correspond to
RAM executions. Each execution consumes exactly its own consecutive words. -/
theorem sequential_runs [NeZero n] (h : Nat.clog 2 n ≤ w) (hw : 1 < 2^w)
    (p : Program) {bound modulus dst : ℕ} (hd : modulus ≠ dst) (hd' : bound ≠ dst) :
    let P := exactRange w n h
    ∀ᵐ ω ∂coins, ∀ i, ∃ j, P.offset ω (i+1) = P.offset ω i + (j+1)*w ∧
      draws w (Nat.clog 2 n) n ((P.rest^[i]) ω) = ((j+1 : ℕ) : ℝ≥0∞) ∧
      ∀ st : State, st.pos = P.offset ω i → st.regs bound = n →
        st.regs modulus = 2 ^ Nat.clog 2 n →
        Runs w p ω (Ram.sampleRange bound modulus dst) st .normal
          (Ram.deliver st dst (P.stream ω i).val ((j+1)*w)) (12*(j+1)+9) := by
  let P := exactRange w n h
  filter_upwards [P.stream_offsets] with ω hω
  intro i
  obtain ⟨q,hq,hoff⟩ := hω i
  obtain ⟨j,hj,rfl⟩ := read_iff.mp hq
  refine ⟨j,hoff,by rw [P.offset_eq]; exact draws_hit hj,?_⟩
  intro st hs hb hm
  exact Ram.sampleRange_hit p hw h hd hd' hb hm (by rwa [hs])

/-- Read each element of a finite table from the next unused word. -/
noncomputable def indexed {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (order : Fin d ≃ E) (h : Nat.clog 2 n ≤ w) : PrefixSampler (E → Fin n) :=
  (exactRange w n h).table order

theorem indexed_expected [NeZero n] (h : Nat.clog 2 n ≤ w) (t : ℕ) :
    let P := exactRange w n h
    (∫⁻ ω, ∑ i ∈ Finset.range t, draws w (Nat.clog 2 n) n ((P.rest^[i]) ω) ∂coins)
      ≤ (t : ℝ≥0∞) * 2 := by
  let P := exactRange w n h
  exact (P.batch_expected (measurable_draws h n) t).le.trans
    (mul_le_mul_right (expected h (Nat.le_pow_clog (by decide) _) (clog_small (NeZero.pos n))) _)

theorem indexed_tail [NeZero n] (h : Nat.clog 2 n ≤ w) (t d : ℕ) :
    let P := exactRange w n h
    coins {ω | ∃ i < t, (d : ℝ≥0∞) < draws w (Nat.clog 2 n) n ((P.rest^[i]) ω)}
      ≤ (t : ℝ≥0∞) * 2⁻¹ ^ d := by
  let P := exactRange w n h
  have he := measurableSet_lt (measurable_const (a := (d : ℝ≥0∞))) (measurable_draws h n)
  exact (P.batch_tail he t).trans (mul_le_mul_right
    (tail h (Nat.le_pow_clog (by decide) _) (clog_small (NeZero.pos n)) d) _)

end RangeSampler

variable {E : Type*} [Fintype E] [DecidableEq E] {d w N b A m : ℕ}
  (order : Fin d ≃ E) (hp : Nat.clog 2 (perturbRange N b) ≤ w)

noncomputable def algorithmSampler (A : ℕ) (hc : Nat.clog 2 (classBudget N) ≤ w) :
    PrefixSampler (AlgorithmTape E N b A) :=
  (RangeSampler.indexed order hp).pair
    (RangeSampler.indexed (Fintype.equivFin (Fin (trialRounds N b A - 1 + 1) × Bool)).symm hc)

noncomputable def scaledSampler (A : ℕ) (hm : Nat.clog 2 m ≤ w) :
    PrefixSampler (ScaledInput E m N b A) :=
  (RangeSampler.indexed order hp).pair
    ((RangeSampler.exactRange w m hm).many (scaledRounds N b A - 1 + 1))

theorem algorithmSampler_law (A : ℕ) (hc : Nat.clog 2 (classBudget N) ≤ w) :
    coins.map (algorithmSampler order hp A hc).stream = iid (uniform (AlgorithmTape E N b A)) :=
  (algorithmSampler order hp A hc).stream_law

theorem scaledSampler_law [NeZero m] (A : ℕ) (hm : Nat.clog 2 m ≤ w) :
    coins.map (scaledSampler order hp A hm).stream = iid (uniform (ScaledInput E m N b A)) :=
  (scaledSampler order hp A hm).stream_law

end GraphicMI
