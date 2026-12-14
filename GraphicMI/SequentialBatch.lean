module

public import GraphicMI.SequentialCost
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite batches of sequential prefix samplers

Batches are read from left to right. The end position and each value
are identified with the corresponding prefix of the sequential stream.
-/

@[expose] public section

namespace GraphicMI.PrefixSampler

open WordRAM MeasureTheory
open scoped ENNReal

variable {α E : Type*} [Fintype α] (P : PrefixSampler α)

def empty (α : Type*) [Fintype α] : PrefixSampler (Fin 0 → α) where
  read _ := some (0, Fin.elim0)
  determined := by intro _ _ _ _ h _; exact h
  mass x := by
    have h : (Fin.elim0 : Fin 0 → α) = x := Subsingleton.elim _ _
    simp [event, h]

def many : (t : ℕ) → PrefixSampler (Fin t → α)
  | 0 => empty α
  | t+1 => (P.pair (many t)).map (Fin.consEquiv (fun _ => α))

def table [Fintype E] [DecidableEq E] {t : ℕ} (order : Fin t ≃ E) : PrefixSampler (E → α) :=
  (P.many t).map (Equiv.arrowCongr order (Equiv.refl α))

variable [Nonempty α]

theorem offset_succ (ω : Bits) (n : ℕ) :
    P.offset ω (n+1) = (P.packet ω).1 + P.offset (P.rest ω) n := by
  rw [offset, Finset.sum_range_succ', offset, Nat.add_comm]
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]

theorem many_read (ω : Bits) (t : ℕ)
    (h : ∀ i < t, ∃ q x, P.read ((P.rest^[i]) ω) = some (q,x)) :
    (P.many t).read ω = some (P.offset ω t, fun i : Fin t => P.stream ω i.val) := by
  induction t generalizing ω with
  | zero =>
    change some (0, (Fin.elim0 : Fin 0 → α)) = _
    exact congrArg some (Prod.ext (by simp [offset]) (Subsingleton.elim _ _))
  | succ t ih =>
    obtain ⟨q,x,hq⟩ := h 0 (Nat.succ_pos _)
    change P.read ω = some (q,x) at hq
    have hn := ih (P.rest ω) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (Nat.succ_lt_succ hi))
    have hrest : P.rest ω = skipBits q ω := by rw [rest,P.packet_read hq]
    have he : (P.pair (P.many t)).read ω = some (P.offset ω (t+1),
        (x, fun i : Fin t => P.stream (P.rest ω) i.val)) := by
      apply (P.sequence_iff (P.many t)).mpr
      exact ⟨q, P.offset (P.rest ω) t, hq, by rwa [← hrest], by rw [offset_succ,P.packet_read hq]⟩
    simp only [many, map, he, Option.map_some]
    refine congrArg some (Prod.ext rfl ?_)
    change Fin.cons x (fun i : Fin t => P.stream (P.rest ω) i.val) =
      fun i : Fin (t+1) => P.stream ω i.val
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change x = P.value ω
      rw [value,P.packet_read hq]
    · exact (P.stream_succ ω j.val).symm

theorem table_read [Fintype E] [DecidableEq E] {t : ℕ} (order : Fin t ≃ E)
    (ω : Bits) (h : ∀ i < t, ∃ q x, P.read ((P.rest^[i]) ω) = some (q,x)) :
    (P.table order).read ω =
      some (P.offset ω t, fun e => P.stream ω (order.symm e).val) := by
  simp only [table, map, P.many_read ω t h, Option.map_some]
  rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem batch_expected {cost : Bits → ℝ≥0∞} (hc : Measurable cost) (t : ℕ) :
    (∫⁻ ω, ∑ i ∈ Finset.range t, cost ((P.rest^[i]) ω) ∂coins) =
      (t : ℝ≥0∞) * ∫⁻ ω, cost ω ∂coins := by
  rw [lintegral_finsetSum _ (f := fun i ω => cost ((P.rest^[i]) ω))
    (fun i _ => hc.comp (P.measurable_rest.iterate i))]
  have he (i : ℕ) : (∫⁻ ω, cost ((P.rest^[i]) ω) ∂coins) = ∫⁻ ω, cost ω ∂coins := by
    rw [← lintegral_map hc (P.measurable_rest.iterate _), P.iterate_law]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem batch_tail {E : Set Bits} (he : MeasurableSet E) (t : ℕ) :
    coins {ω | ∃ i < t, (P.rest^[i]) ω ∈ E} ≤ (t : ℝ≥0∞) * coins E := by
  have hu : {ω | ∃ i < t, (P.rest^[i]) ω ∈ E} = ⋃ i : Fin t, (P.rest^[i.val]) ⁻¹' E := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩
  rw [hu]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hi (i : Fin t) : coins ((P.rest^[i.val]) ⁻¹' E) = coins E := by
    rw [← Measure.map_apply (P.measurable_rest.iterate _) he, P.iterate_law]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

end GraphicMI.PrefixSampler
