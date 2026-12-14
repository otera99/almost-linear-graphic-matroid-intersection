module

public import GraphicMI.SamplingTrial

/-! # Sequential attempts on fresh unread suffixes

After a successful first attempt, a second attempt consumes the next
bits. On rejection it is skipped. Its cost on that suffix can still
serve as an upper bound. No uniformity of the first answer is needed. -/

@[expose] public section
namespace GraphicMI.Sampling.Attempt
open WordRAM MeasureTheory
open scoped ENNReal

variable {α β γ : Type*} (A : Attempt α) (B : Attempt β) (f : α → β → γ)

def forget : Attempt Unit where
  read ω := (A.read ω).map fun p => (p.1,none)
  determined := A.determined.mapVal (fun _ _ => none)
  done := A.done.mono fun _ ⟨q,x,h⟩ => ⟨q,none,by simp [h]⟩

def suffix := A.forget.rest

theorem suffix_read {ω : Bits} {q x} (h : A.read ω = some (q,x)) :
    A.suffix ω = skipBits q ω := by
  exact A.forget.rest_of_failure (by simp [forget,h])

theorem measurable_suffix : Measurable A.suffix := A.forget.measurable_rest

theorem suffix_map : coins.map A.suffix = coins := by
  have hs : A.forget.failed =ᵐ[coins] Set.univ := by
    filter_upwards [A.done] with ω h
    obtain ⟨q,x,hq⟩ := h
    exact ⟨fun _ => trivial,fun _ => ⟨q,by simp [forget,hq]⟩⟩
  have hh : A.forget.pending 1 = A.forget.failed := by
    ext ω
    simp [pending]
  have hm := A.forget.suffix_law 1
  rw [hh,Measure.restrict_congr_set hs,Measure.restrict_univ,measure_congr hs,
    measure_univ,pow_one,one_smul,Function.iterate_one] at hm
  exact hm

theorem suffix_budget {c : Cost} {n : ℕ} (hc : Budget c n) :
    Budget (fun ω => c (A.suffix ω)) n := by
  refine ⟨hc.measurable.comp A.measurable_suffix,?_,fun d => ?_⟩
  · rw [← lintegral_map hc.measurable A.measurable_suffix,A.suffix_map]
    exact hc.expected
  · have hm := measurableSet_lt (measurable_const (a := (12*(d:ℝ≥0∞)+26)*n)) hc.measurable
    exact (Measure.map_apply A.measurable_suffix hm).symm.le.trans
      (by rw [A.suffix_map]; exact hc.tail d)

def nextRead (ω : Bits) (x : ℕ × Option α) : Option (ℕ × Option γ) :=
  match x.2 with
  | none => some (x.1,none)
  | some a => (B.read (skipBits x.1 ω)).map fun y => (x.1+y.1,y.2.map (f a))

def chain : Attempt γ where
  read ω := (A.read ω).bind (nextRead B f ω)
  determined := by
    intro ω ω' q y h he
    obtain ⟨⟨u,x⟩,hu,hx⟩ := Option.bind_eq_some_iff.mp h
    cases x with
    | none =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hx)
      exact Option.bind_eq_some_iff.mpr ⟨_,A.determined hu he,rfl⟩
    | some x =>
      obtain ⟨⟨v,z⟩,hv,hz⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
      have hu' := A.determined (ω' := ω') hu (fun i hi => he i (by omega))
      have hv' := B.determined (ω' := skipBits u ω') hv (fun i hi => he (u+i) (by omega))
      exact Option.bind_eq_some_iff.mpr ⟨_,hu',Option.map_eq_some_iff.mpr ⟨_,hv',rfl⟩⟩
  done := by
    have hf : ∀ᵐ σ ∂coins.map A.suffix, ∃ q x, B.read σ = some (q,x) := by
      rw [A.suffix_map]
      exact B.done
    filter_upwards [A.done,ae_of_ae_map A.measurable_suffix.aemeasurable hf] with ω ha hb
    obtain ⟨u,x,hu⟩ := ha
    obtain ⟨v,y,hv⟩ := hb
    rw [A.suffix_read hu] at hv
    cases x with
    | none => exact ⟨u,none,by simp [hu,nextRead]⟩
    | some a => exact ⟨u+v,y.map (f a),by simp [hu,nextRead,hv]⟩

theorem chain_iff {ω : Bits} {q : ℕ} {z : Option γ} :
    (A.chain B f).read ω = some (q,z) ↔
      ∃ u x, A.read ω = some (u,x) ∧
        match x with
        | none => q = u ∧ z = none
        | some a => ∃ v y, q = u+v ∧ B.read (skipBits u ω) = some (v,y) ∧ z = y.map (f a) := by
  simp only [chain,Option.bind_eq_some_iff,Prod.exists]
  apply exists_congr
  intro u
  apply exists_congr
  rintro (_|a)
  · simp [nextRead,eq_comm]
  · simp only [nextRead,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq]
    grind

theorem chain_reject :
    coins (A.chain B f).failed ≤ coins A.failed + coins B.failed := by
  have h : (A.chain B f).failed ⊆ A.failed ∪ A.suffix ⁻¹' B.failed := by
    rintro ω ⟨q,hq⟩
    obtain ⟨u,(_|a),hu,hs⟩ := (chain_iff _ _ _).mp hq
    · exact Or.inl ⟨u,hu⟩
    obtain ⟨v,(_|y),_,hv,hr⟩ := hs
    · exact Or.inr ⟨v,by rw [A.suffix_read hu]; exact hv⟩
    cases hr
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [← Measure.map_apply A.measurable_suffix B.measurable_failed,A.suffix_map]

end GraphicMI.Sampling.Attempt
