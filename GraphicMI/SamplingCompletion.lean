module

public import GraphicMI.SamplingSolver

/-!
# Complete the observed transcript for flow-cost accounting

The extension is a function only of the logged answers. Every lookup
of the executed adaptive path agrees with the selected full tape.
Unobserved cells of the extension are irrelevant to this trial.
-/

@[expose] public section

namespace GraphicMI

open Adaptive Sampling

namespace Adaptive.Tree

variable {ι β γ : Type*} {T : ι → Type*} [DecidableEq ι]
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (P : Source T)

theorem online_pure (t : Tree T β) (c : Cache T) (f : β → γ) (ω : Bits) :
    (t.bind fun x => .ret (f x)).online P c ω = f (t.online P c ω) := by
  induction t generalizing c ω with
  | ret => rfl
  | ask i next ih =>
    rw [bind,online,online]
    cases lookup c i with
    | some x => exact ih x c ω
    | none => exact ih _ _ _

theorem online_result (t : Tree T β) (c : Cache T) (ω : Bits) :
    (t.logged.online P c ω).1 = t.online P c ω := by
  induction t generalizing c ω with
  | ret => rfl
  | ask i next ih =>
    rw [logged,online,online]
    cases lookup c i <;> simp only [online_pure] <;> exact ih _ _ _

open Classical in
noncomputable def extend (t : Tree T β) (p : β × Cache T) : Table T :=
  if h : ∃ τ, t.logged.eval τ = p then h.choose else fun _ => Classical.choice inferInstance

noncomputable def replay (t : Tree T β) (ω : Bits) : Table T :=
  t.extend (t.logged.online P [] ω)

theorem replay_log (t : Tree T β) (ω : Bits) :
    t.logged.eval (t.replay P ω) = t.logged.online P [] ω := by
  have h := t.logged.online_table P ω
  rw [replay,extend,dite_eq_left h]
  exact h.choose_spec

theorem replay_eval (t : Tree T β) (ω : Bits) :
    t.eval (t.replay P ω) = t.online P [] ω := by
  rw [← t.logged_result,t.replay_log,t.online_result]

variable [Fintype ι] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

theorem measurable_replay (t : Tree T β) : Measurable (t.replay P) :=
  fun S _ => (t.logged.online_law P [] (fun p => t.extend p ∈ S)).1

end Adaptive.Tree

namespace Sampling

variable {β γ : Type*} {A : Attempt β} {valid : β → Prop} {c : Cost} {n M : ℕ}

def Attempt.map (A : Attempt β) (f : β → γ) : Attempt γ where
  read ω := (A.read ω).map fun z => (z.1,z.2.map f)
  determined := A.determined.mapVal (fun _ x => x.map f)
  done := by
    filter_upwards [A.done] with ω h
    obtain ⟨q,x,hq⟩ := h
    exact ⟨q,x.map f,by simp [hq]⟩

theorem Attempt.map_agrees {x : Bits → Option β} (h : A.Agrees x) (f : β → γ) :
    (A.map f).Agrees (fun ω => (x ω).map f) := by
  intro ω q y hy
  obtain ⟨⟨r,z⟩,hr,he⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact congrArg (Option.map f) (h ω _ _ hr)

theorem Estimate.map (h : Estimate A valid c n M) (f : β → γ) {post : γ → Prop}
    (hs : ∀ x, valid x → post (f x)) : Estimate (A.map f) post c n M := by
  refine ⟨?_,?_,h.positive,h.work⟩
  · intro ω q y hy
    obtain ⟨⟨r,z⟩,hr,he⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨x,rfl,rfl⟩ := Option.map_eq_some_iff.mp (Prod.mk.inj he).2
    exact hs x (h.correct ω _ _ hr)
  · refine (MeasureTheory.measure_mono ?_).trans h.reject
    rintro ω ⟨q,hq⟩
    obtain ⟨⟨r,z⟩,hr,he⟩ := Option.map_eq_some_iff.mp hq
    exact ⟨r,by rwa [← Option.map_eq_none_iff.mp (Prod.mk.inj he).2]⟩

end Sampling
end GraphicMI
