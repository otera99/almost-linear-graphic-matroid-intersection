module

public import GraphicMI.AdaptiveTransfer
public import GraphicMI.Ram.SampleTableLaw
import Mathlib.Tactic.Ring

/-!
# Bounds for adaptive sampling costs

A unit of budget is one bounded integer or one array setup. No
independence between time and acceptance is assumed. Branches selected
by the prefix read use the actual unread suffix.
-/

@[expose] public section
namespace GraphicMI.Sampling

open MeasureTheory WordRAM Restart Adaptive
open scoped ENNReal

abbrev Cost := Bits → ℝ≥0∞

structure Budget (c : Cost) (n : ℕ) : Prop where
  measurable : Measurable c
  expected : (∫⁻ ω, c ω ∂coins) ≤ (50:ℝ≥0∞) * n
  tail : ∀ d : ℕ, coins {ω | (12*(d:ℝ≥0∞)+26)*n < c ω} ≤ (n:ℝ≥0∞) * 2⁻¹ ^ d

namespace Budget

variable {a b : Cost} {n m : ℕ}

theorem zero (n : ℕ) : Budget (fun _ => 0) n :=
  ⟨measurable_const,by simp,fun d => by simp⟩

theorem mono (ha : Budget a n) (h : n ≤ m) : Budget a m := by
  have hn : (n : ℝ≥0∞) ≤ m := by exact_mod_cast h
  refine ⟨ha.measurable,ha.expected.trans (mul_le_mul_right hn _),fun d => ?_⟩
  exact (measure_mono (fun _ hw => (mul_le_mul_right hn _).trans_lt hw)).trans
    ((ha.tail d).trans (mul_le_mul_left hn _))

theorem add (ha : Budget a n) (hb : Budget b m) :
    Budget (fun ω => a ω + b ω) (n+m) := by
  refine ⟨ha.measurable.add hb.measurable,?_,fun d => ?_⟩
  · rw [lintegral_add_left ha.measurable,Nat.cast_add,mul_add]
    exact add_le_add ha.expected hb.expected
  · let D : ℝ≥0∞ := 12*(d:ℝ≥0∞)+26
    have hs : {ω | D*((n+m : ℕ) : ℝ≥0∞) < a ω + b ω} ⊆
        {ω | D*n < a ω} ∪ {ω | D*m < b ω} := by
      intro ω hw
      rw [Set.mem_ofPred,Nat.cast_add,mul_add] at hw
      by_contra h
      exact hw.not_ge (add_le_add (le_of_not_gt fun e => h (.inl e))
        (le_of_not_gt fun e => h (.inr e)))
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [Nat.cast_add,add_mul (n : ℝ≥0∞)]
    exact add_le_add (ha.tail d) (hb.tail d)

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (P : PrefixSampler α)

theorem suffix (ha : Budget a n) : Budget (fun ω => a (P.rest ω)) n := by
  refine ⟨ha.measurable.comp P.measurable_rest,?_,fun d => ?_⟩
  · rw [← lintegral_map ha.measurable P.measurable_rest,P.rest_law]
    exact ha.expected
  · have hm := measurableSet_lt (measurable_const (a := (12*(d:ℝ≥0∞)+26)*n)) ha.measurable
    exact (Measure.map_apply P.measurable_rest hm).symm.le.trans (by rw [P.rest_law]; exact ha.tail d)

theorem branches (f : α → Cost) (h : ∀ x, Budget (f x) n) :
    Budget (fun ω => f (P.value ω) (P.rest ω)) n := by
  let V := fun x => {ω | P.value ω = x}
  have hv (x) : MeasurableSet (V x) := (measurableSet_singleton x).preimage P.measurable_value
  let D := fun x => (V x).indicator (fun ω => f x (P.rest ω))
  have md (x) : Measurable (D x) :=
    ((h x).measurable.comp P.measurable_rest).indicator (hv x)
  have he : (fun ω => f (P.value ω) (P.rest ω)) = fun ω => ∑ x, D x ω := by
    funext ω
    rw [Finset.sum_eq_single (P.value ω)]
    · simp [D,V]
    · intro x _ hx
      simp [D,V,Ne.symm hx]
    · simp
  have one : (∑ x : α, uniform α {x}) = 1 := by
    simp
  refine ⟨he.symm ▸ Finset.measurable_sum _ (fun x _ => md x),?_,fun d => ?_⟩
  · rw [he,lintegral_finsetSum _ (f := D) (fun x _ => md x)]
    have per (x : α) : (∫⁻ ω, D x ω ∂coins) ≤ uniform α {x} * (50*n) := by
      have hmap : (coins.restrict (V x)).map P.rest = uniform α {x} • coins := by
        apply Measure.ext
        intro S hs
        rw [Measure.map_apply P.measurable_rest hs,
          Measure.restrict_apply (hs.preimage P.measurable_rest),Set.inter_comm,smul_apply,smul_eq_mul]
        exact P.joint_singleton x hs
      unfold D
      rw [lintegral_indicator (hv x),← lintegral_map (h x).measurable P.measurable_rest,
        hmap,lintegral_smul_measure,smul_eq_mul]
      exact mul_le_mul_right (h x).expected _
    exact (Finset.sum_le_sum (fun x _ => per x)).trans_eq (by rw [← Finset.sum_mul,one,one_mul])
  · let E := fun x => {ω | (12*(d:ℝ≥0∞)+26)*n < f x ω}
    have ht := branch_law P E (fun x => measurableSet_lt measurable_const (h x).measurable)
    refine ht.2.le.trans ((Finset.sum_le_sum
      (fun x _ => mul_le_mul_right ((h x).tail d) (uniform α {x}))).trans_eq ?_)
    rw [← Finset.sum_mul,one,one_mul]

variable {w N : ℕ}

theorem array [NeZero N] (h : Nat.clog 2 N ≤ w) (t pos : ℕ) :
    Budget (Ram.SampleRegs.steps h t pos) (t+1) := by
  refine ⟨Ram.SampleRegs.measurable_steps h t pos,
    (Ram.SampleRegs.fill_expected h t pos).trans ?_,fun d => ?_⟩
  · rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact add_le_add (mul_le_mul_left (by exact_mod_cast (show 46 ≤ 50 by decide) : (46:ℝ≥0∞) ≤ 50) _) (by exact_mod_cast (show 4 ≤ 50 by decide))
  · have hle : ((12*(t*d)+22*t+4 : ℕ):ℝ≥0∞) ≤ (12*(d:ℝ≥0∞)+26)*((t+1:ℕ):ℝ≥0∞) := by
      push_cast
      change _ ≤ _ * ((t : ℝ≥0∞)+1)
      have he : (12*(d:ℝ≥0∞)+26)*(t+1) =
          12*(t*d)+22*t+4 + (4*t + 12*d + 22) := by ring
      rw [he]
      exact self_le_add_right _ _
    refine (measure_mono (fun _ hw => hle.trans_lt hw)).trans
      ((Ram.SampleRegs.fill_tail h t pos d).trans ?_)
    exact mul_le_mul_left (by exact_mod_cast Nat.le_succ t) _

end Budget
end GraphicMI.Sampling
