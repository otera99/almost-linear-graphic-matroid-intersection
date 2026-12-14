module

public import GraphicMI.Adaptive

/-!
# Law and realizability of adaptive projections

The output includes the entire sequence of requested table cells when
the query tree is instrumented by `logged`. The implementation consumes
the next unused prefix only at cache misses.
-/

@[expose] public section

namespace GraphicMI.Adaptive

open MeasureTheory WordRAM Restart
open scoped ENNReal

universe u v z

theorem branch_law {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PrefixSampler α) (E : α → Set Bits)
    (hm : ∀ x, MeasurableSet (E x)) :
    MeasurableSet {ω | P.rest ω ∈ E (P.value ω)} ∧
      coins {ω | P.rest ω ∈ E (P.value ω)} = ∑ x, uniform α {x} * coins (E x) := by
  let S := fun x => {ω | P.value ω = x ∧ P.rest ω ∈ E x}
  have he : {ω | P.rest ω ∈ E (P.value ω)} = ⋃ x, S x := by ext ω; simp [S]
  have hS (x : α) : MeasurableSet (S x) :=
    ((measurableSet_singleton x).preimage P.measurable_value).inter ((hm x).preimage P.measurable_rest)
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.1.symm.trans hj.1)
  rw [he, measure_iUnion hd hS, tsum_fintype]
  exact ⟨MeasurableSet.iUnion hS, Finset.sum_congr rfl fun x _ => P.joint_singleton x (hm x)⟩

namespace Tree

variable {ι : Type u} {T : ι → Type v} {β : Type z} [DecidableEq ι]
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (P : Source T)

/-- Partial evaluator on the actual bit stream. No list allocation for a
repeated key. Failure represents divergence of an individual sampler. -/
def read : Tree T β → Cache T → Bits → Option (ℕ × β)
  | .ret x, _, _ => some (0,x)
  | .ask i next, c, ω =>
      match lookup c i with
      | some x => (next x).read c ω
      | none => ((P i).read ω).bind fun a =>
          ((next a.2).read (⟨i,a.2⟩ :: c) (skipBits a.1 ω)).map (fun b => (a.1 + b.1, b.2))

omit [∀ i, Nonempty (T i)] in
theorem determined (t : Tree T β) (c : Cache T) : PrefixDetermined (t.read P c) := by
  induction t generalizing c with
  | ret x => intro _ _ _ _ h _; exact h
  | ask i next ih =>
    unfold PrefixDetermined
    simp only [read]
    cases hi : lookup c i with
    | some x => exact ih x c
    | none =>
      intro ω ω' q x h he
      obtain ⟨⟨a,y⟩,ha,hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b,z⟩,hz,hq⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
      have ha' := (P i).determined (ω' := ω') ha (fun j hj => he j (by omega))
      have hb' := ih y (⟨i,y⟩ :: c) (ω' := skipBits a ω') hz (fun j hj => he (a+j) (by omega))
      exact Option.bind_eq_some_iff.mpr ⟨(a,y),ha',
        Option.map_eq_some_iff.mpr ⟨(b,z),hb',rfl⟩⟩

variable [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

/-- A finite number of prefix reads suffices almost surely, with the
answer given by the total evaluator. -/
theorem realized (t : Tree T β) (c : Cache T) :
    ∀ᵐ ω ∂coins, ∃ q, t.read P c ω = some (q, t.online P c ω) := by
  induction t generalizing c with
  | ret x => exact Filter.Eventually.of_forall (fun _ => ⟨0,rfl⟩)
  | ask i next ih =>
    simp only [read, online]
    cases hi : lookup c i with
    | some x => exact ih x c
    | none =>
      let C := fun x : T i => (⟨i,x⟩ :: c)
      have hall : ∀ᵐ ω ∂coins, ∀ x : T i, ∃ q,
          (next x).read P (C x) ((P i).rest ω) = some (q, (next x).online P (C x) ((P i).rest ω)) := by
        rw [ae_all_iff]
        intro x
        have h := ih x (C x)
        rw [← (P i).rest_law] at h
        exact ae_of_ae_map (P i).measurable_rest.aemeasurable h
      filter_upwards [(P i).done, hall] with ω hω hx
      obtain ⟨q,x,hq⟩ := hω
      obtain ⟨r,hr⟩ := hx x
      have hp := (P i).packet_read hq
      simp only [PrefixSampler.rest, hp, C] at hr
      exact ⟨q+r, by simp only [hq, Option.bind_some, hr, Option.map_some,
        PrefixSampler.rest, PrefixSampler.value, hp]⟩

variable [Fintype ι]

theorem online_law (t : Tree T β) (c : Cache T) (B : β → Prop) :
    MeasurableSet {ω | B (t.online P c ω)} ∧
    coins {ω | B (t.online P c ω)} =
      uniform (Table T) {τ | B (t.eval (complete c τ))} := by
  induction t generalizing c with
  | ret x =>
    by_cases h : B x <;> simp [online,eval,h]
  | ask i next ih =>
    simp only [online, eval]
    cases hi : lookup c i with
    | some x =>
      have hv (τ : Table T) : complete c τ i = x := by simp [complete,hi]
      simp only [hv]
      exact ih x c
    | none =>
      let C := fun x : T i => (⟨i,x⟩ :: c)
      let E := fun x : T i => {ω | B ((next x).online P (C x) ω)}
      have hb := branch_law (P i) E (fun x => (ih x (C x)).1)
      refine ⟨hb.1, hb.2.trans ?_⟩
      let Z := fun τ : Table T => B ((next (complete c τ i)).eval (complete c τ))
      refine Eq.trans ?_ (resample i Z)
      apply Finset.sum_congr rfl
      intro x _
      have hx (τ : Table T) : complete c (Function.update τ i x) i = x := by
        simp [complete,hi]
      dsimp only [E, Z, C]
      rw [(ih x _).2]
      simp only [complete_push hi, hx]

theorem law (t : Tree T β) (B : β → Prop) :
    coins {ω | B (t.online P [] ω)} = uniform (Table T) {τ | B (t.eval τ)} :=
  (t.online_law P [] B).2

theorem transcript_law (t : Tree T β) (B : β × Cache T → Prop) :
    coins {ω | B (t.logged.online P [] ω)} =
      uniform (Table T) {τ | B (t.logged.eval τ)} := t.logged.law P B

end Tree

end GraphicMI.Adaptive
