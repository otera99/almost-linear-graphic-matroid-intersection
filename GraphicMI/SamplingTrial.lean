module

public import GraphicMI.SamplingRestart

/-! Exact successful prefix reads and Las Vegas bounds for a complete trial. -/

@[expose] public section
namespace GraphicMI.Sampling

open MeasureTheory WordRAM Adaptive
open scoped ENNReal

variable {α β γ ι : Type*} {T : ι → Type*}
  [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

namespace Attempt

variable (A : Attempt β) (x : Bits → Option β)

def Agrees : Prop := ∀ ω q y, A.read ω = some (q,y) → x ω = y

theorem failed_eq (h : A.Agrees x) :
    coins A.failed = coins {ω | x ω = none} := by
  apply measure_congr
  filter_upwards [A.done] with ω hw
  obtain ⟨q,y,hq⟩ := hw
  exact ⟨fun ⟨r,hr⟩ => h ω r _ hr,fun hx => ⟨q,by rw [hq,← h ω q _ hq,hx]⟩⟩

variable (P : Source T)

omit [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] in
theorem read_eq (t : Tree T β) (c : Cache T) {ω : Bits} {q : ℕ} {y : β}
    (h : t.read P c ω = some (q,y)) : t.online P c ω = y := by
  induction t generalizing c ω q with
  | ret x => exact (Prod.mk.inj (Option.some.inj h)).2
  | ask i next ih =>
    rw [Tree.online]
    rw [Tree.read] at h
    cases hi : lookup c i with
    | some x =>
      rw [hi] at h
      exact ih x c h
    | none =>
      rw [hi] at h
      obtain ⟨⟨a,x⟩,ha,hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b,z⟩,hz,he⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp only [PrefixSampler.value,PrefixSampler.rest,(P i).packet_read ha]
      exact ih x (⟨i,x⟩ :: c) hz

def tree (t : Tree T (Option β)) : Attempt β where
  read := t.read P []
  determined := t.determined P []
  done := (t.realized P []).mono fun _ ⟨q,hq⟩ => ⟨q,_,hq⟩

theorem tree_agrees (t : Tree T (Option β)) :
    (tree P t).Agrees (t.online P []) := fun _ _ _ h => read_eq P t [] h

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (S : PrefixSampler α)

def initial (ts : α → Tree T (Option β)) (f : β → γ) : Attempt γ where
  read ω := (S.read ω).bind fun a =>
    ((ts a.2).read P [] (skipBits a.1 ω)).map fun b => (a.1+b.1,b.2.map f)
  determined := by
    intro ω ω' q y h he
    obtain ⟨⟨a,t⟩,ha,hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,z⟩,hz,hq⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    have ha' := S.determined (ω' := ω') ha (fun i hi => he i (by omega))
    have hb' := (ts t).determined P [] (ω' := skipBits a ω') hz (fun i hi => he (a+i) (by omega))
    exact Option.bind_eq_some_iff.mpr ⟨(a,t),ha',
      Option.map_eq_some_iff.mpr ⟨(b,z),hb',rfl⟩⟩
  done := by
    filter_upwards [first_realized P S ts] with ω h
    obtain ⟨q,r,hq,hr⟩ := h
    exact ⟨q+r,((ts (S.value ω)).online P [] (S.rest ω)).map f,by simp only [hq,Option.bind_some,hr,Option.map_some]⟩

theorem initial_agrees (ts : α → Tree T (Option β)) (f : β → γ) :
    (initial P S ts f).Agrees (fun ω => ((ts (S.value ω)).online P [] (S.rest ω)).map f) := by
  intro ω q y h
  obtain ⟨⟨a,t⟩,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,z⟩,hz,hq⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
  simp only [PrefixSampler.value,PrefixSampler.rest,S.packet_read ha]
  exact congrArg (Option.map f) (read_eq P (ts t) [] hz)

def fixed (f : α → Option β) : Attempt β where
  read ω := (S.read ω).map fun z => (z.1,f z.2)
  determined := S.determined.mapVal (fun _ x => f x)
  done := by
    filter_upwards [S.done] with ω h
    obtain ⟨q,z,hq⟩ := h
    exact ⟨q,f z,by simp [hq]⟩

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem fixed_agrees (f : α → Option β) :
    (fixed S f).Agrees (fun ω => f (S.value ω)) := by
  intro ω q y h
  obtain ⟨⟨r,z⟩,hr,hz⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
  simp only [PrefixSampler.value,S.packet_read hr]

end Attempt

/-- Exactness for every accepted finite read plus the two input bounds for
`Estimate.restart`. A unit of budget is one array setup or one integer. -/
structure Estimate (A : Attempt β) (valid : β → Prop) (c : Cost) (n M : ℕ) : Prop where
  correct : ∀ ω q y, A.read ω = some (q,some y) → valid y
  reject : coins A.failed ≤ (M:ℝ≥0∞)⁻¹
  positive : 2 ≤ M
  work : Budget c n

variable {A : Attempt β} {valid : β → Prop} {c : Cost} {n M : ℕ}

theorem estimate {x : Bits → Option β} (hx : A.Agrees x)
    (correct : ∀ ω y, x ω = some y → valid y)
    (risk : coins {ω | x ω = none} ≤ (M:ℝ≥0∞)⁻¹)
    (hM : 2 ≤ M) (work : Budget c n) : Estimate A valid c n M :=
  ⟨fun ω q y h => correct ω y (hx ω q _ h),by rwa [A.failed_eq x hx],hM,work⟩

theorem Estimate.restart (h : Estimate A valid c n M) (T : ℝ≥0∞) :
    let total := A.total (fun ω => T + c ω)
    (∀ᵐ ω ∂coins, ∃ j q x, ω ∈ A.pending j ∧
      A.read ((A.rest^[j]) ω) = some (q,some x) ∧ valid x) ∧
    (∀ j, coins (A.pending j) ≤ (M:ℝ≥0∞)⁻¹ ^ j) ∧
    (∫⁻ ω, total ω ∂coins) ≤ 2 * (T + 50*n) ∧
    ∀ d : ℕ, coins {ω | T + (12*(d:ℝ≥0∞)+26)*n < total ω} ≤
      (M:ℝ≥0∞)⁻¹ + (n:ℝ≥0∞)*2⁻¹ ^ d := by
  obtain ⟨ht,hb⟩ := A.bound h.work h.reject (ENNReal.inv_le_inv.mpr
    (by exact_mod_cast h.positive)) T
  refine ⟨?_,hb⟩
  filter_upwards [ht] with ω hw
  obtain ⟨j,q,x,hj,hx⟩ := hw
  exact ⟨j,q,x,hj,hx,h.correct _ _ _ hx⟩

end GraphicMI.Sampling
