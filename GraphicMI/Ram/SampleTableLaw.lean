module

public import GraphicMI.Ram.SampleTable
import Mathlib.Tactic.Ring

/-!
# Law and time of the word-RAM bounded-integer loop

At each initial bit offset, the written table has the exact uniform
product law and the suffix available to subsequent code is independent
of that table. We count all loop tests, random words and writes.
-/

@[expose] public section

namespace GraphicMI.Ram.SampleRegs

open WordRAM RangeSampler MeasureTheory Restart
open scoped ENNReal

variable {w n t a : ℕ} [NeZero n] (h : Nat.clog 2 n ≤ w)

noncomputable def values (t pos : ℕ) (ω : Bits) :=
  ((exactRange w n h).many t).value (skipBits pos ω)

noncomputable def remaining (t pos : ℕ) (ω : Bits) :=
  ((exactRange w n h).many t).rest (skipBits pos ω)

noncomputable def steps (t pos : ℕ) (ω : Bits) : ℝ≥0∞ :=
  12 * words h t (skipBits pos ω) + 22 * t + 4

/-- The coin suffix starts at the post-state's actual position. -/
theorem fill_ae (R : SampleRegs) (p : Program) (hw : 1 < 2 ^ w)
    {st : State} (hs : R.Inputs st n a t) (ha : a+t < 2^w) :
    ∀ᵐ ω ∂coins, ∃ d z, Runs w p ω R.fill st .normal z (12*d+22*t+4) ∧
      R.Post st z a (d*w) (values h t st.pos ω) ∧
      skipBits z.pos ω = remaining h t st.pos ω ∧
      steps h t st.pos ω = ((12*d+22*t+4 : ℕ) : ℝ≥0∞) := by
  let P := (exactRange w n h).many t
  have he : ∀ᵐ σ ∂coins.map (skipBits st.pos), ∃ q x, P.read σ = some (q,x) := by
    rw [show coins.map (skipBits st.pos) = coins from coins_map_shift _]
    exact P.done
  filter_upwards [ae_of_ae_map (measurable_skipBits st.pos).aemeasurable he] with ω hω
  obtain ⟨q,x,hq⟩ := hω
  obtain ⟨d,z,rfl,hd,hr,hpost⟩ := R.fill_read h p hw hs ha hq
  have hp := P.packet_read hq
  refine ⟨d,z,hr,?_,?_,?_⟩
  · change R.Post st z a (d*w) (P.packet (skipBits st.pos ω)).2
    rw [hp]
    exact hpost
  · change skipBits z.pos ω = skipBits (P.packet (skipBits st.pos ω)).1 (skipBits st.pos ω)
    rw [hp,hpost.1]
    funext j
    simp [skipBits,Nat.add_assoc]
  · simp [steps,hd]

/-- Even when the duration is random, the unread suffix is fresh. -/
theorem fill_joint (t pos : ℕ) (A : Set (Fin t → Fin n)) {S : Set Bits} (hs : MeasurableSet S) :
    coins {ω | values h t pos ω ∈ A ∧ remaining h t pos ω ∈ S} =
      uniform (Fin t → Fin n) A * coins S := by
  let P := (exactRange w n h).many t
  let E := {ω | P.value ω ∈ A ∧ P.rest ω ∈ S}
  have hm : MeasurableSet E :=
    (A.toFinite.measurableSet.preimage P.measurable_value).inter (hs.preimage P.measurable_rest)
  exact (coins_shift_preimage_eq pos hm).trans (P.joint A hs)

theorem fill_tail (t pos d : ℕ) :
    coins {ω | ((12*(t*d)+22*t+4 : ℕ) : ℝ≥0∞) < steps h t pos ω} ≤
      (t : ℝ≥0∞) * 2⁻¹ ^ d := by
  let P := exactRange w n h
  let slow := {ω | ∃ i < t, (d : ℝ≥0∞) < draws w (Nat.clog 2 n) n ((P.rest^[i]) ω)}
  refine (measure_mono ?_).trans ((coins_shift_preimage_le pos slow).trans (indexed_tail h t d))
  intro ω hω
  change skipBits pos ω ∈ slow
  by_contra hh
  have hsum : words h t (skipBits pos ω) ≤ ((t*d : ℕ) : ℝ≥0∞) := by
    unfold words
    refine (Finset.sum_le_sum (s := Finset.range t) (g := fun _ => (d : ℝ≥0∞)) ?_).trans ?_
    · intro i hi
      exact le_of_not_gt fun hgt => hh ⟨i, Finset.mem_range.mp hi, hgt⟩
    · simp
  change _ < steps h t pos ω at hω
  apply hω.not_ge
  simp only [steps,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at *
  exact add_le_add_left (add_le_add_left (mul_le_mul_right hsum _) _) _

theorem measurable_words (t : ℕ) : Measurable (words h t) := by
  let P := exactRange w n h
  exact Finset.measurable_sum (Finset.range t)
    (f := fun i ω => draws w (Nat.clog 2 n) n ((P.rest^[i]) ω))
    (fun i _ => (measurable_draws h n).comp (P.measurable_rest.iterate i))

theorem measurable_steps (t pos : ℕ) : Measurable (steps h t pos) :=
  ((measurable_const.mul ((measurable_words h t).comp (measurable_skipBits pos))).add
    measurable_const).add measurable_const

theorem fill_expected (t pos : ℕ) :
    (∫⁻ ω, steps h t pos ω ∂coins) ≤ 46 * (t : ℝ≥0∞) + 4 := by
  unfold steps
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (f := fun ω => words h t (skipBits pos ω)) ((measurable_words h t).comp (measurable_skipBits pos)),
    ← lintegral_map (measurable_words h t) (measurable_skipBits pos),
    show coins.map (skipBits pos) = coins from coins_map_shift _]
  simp only [lintegral_const, measure_univ, mul_one]
  refine (add_le_add_left (add_le_add_left (mul_le_mul_right (indexed_expected h t) 12) _) _).trans ?_
  exact le_of_eq (by ring)

include h in
theorem fill_prob (R : SampleRegs) (p : Program) (hw : 1 < 2 ^ w) (ha : a+t < 2^w) (d : ℕ) :
    ProbTriple w p R.fill (fun st => R.Inputs st n a t)
      (fun st o z c => o = .normal ∧ c ≤ 12*(t*d)+22*t+4 ∧
        ∃ q x, R.Post (n := n) (t := t) st z a q x)
      ((t : ℝ≥0∞) * 2⁻¹ ^ d) := by
  intro st hs
  refine (measure_mono_ae ?_).trans (fill_tail h t st.pos d)
  filter_upwards [R.fill_ae h p hw hs ha] with ω hω
  obtain ⟨j,z,hr,hpost,_,hc⟩ := hω
  intro hfail
  rw [hc,Nat.cast_lt]
  exact Nat.lt_of_not_ge fun hle => hfail ⟨_,_,_,hr,rfl,hle,_,_,hpost⟩

end GraphicMI.Ram.SampleRegs
