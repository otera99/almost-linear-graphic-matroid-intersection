module

public import GraphicMI.Sampling

/-!
# Sampling work along the adaptive path

Every miss is charged for its own sampler, and a hit uses no random
words. The deterministic bound on the weighted transcript may depend
on consistency with all previously observed answers.
-/

@[expose] public section

namespace GraphicMI.Adaptive.Tree

open Sampling

variable {ι β : Type*} {T : ι → Type*} [DecidableEq ι]
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (P : Source T) (C : ι → Cost)

/-- The input to each cost is the exact suffix consumed by that sampler. -/
noncomputable def sampling : Tree T β → Cache T → Cost
  | .ret _, _ => fun _ => 0
  | .ask i next, c =>
    match lookup c i with
    | some x => (next x).sampling c
    | none => fun ω =>
      let x := (P i).value ω
      C i ω + (next x).sampling (⟨i,x⟩ :: c) ((P i).rest ω)

variable [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
  (w : ι → ℕ) (hc : ∀ i, Budget (C i) (w i))

include hc in
theorem sampling_budget (t : Tree T β) (c : Cache T) (n : ℕ)
    (bound : ∀ τ, t.weight w (complete c τ) ≤ n) :
    Budget (t.sampling P C c) n := by
  induction t generalizing c n with
  | ret => exact Budget.zero n
  | ask i next ih =>
    rw [sampling]
    simp only [weight_ask] at bound
    cases hi : lookup c i with
    | some x =>
      apply ih x c n
      intro τ
      have he : complete c τ i = x := by simp [complete,hi]
      exact (Nat.le_add_left _ (w i)).trans (by simpa only [he] using bound τ)
    | none =>
      let A := fun x : T i => ⟨i,x⟩ :: c
      have hw : w i ≤ n := (Nat.le_add_right _ _).trans
        (bound (fun _ => Classical.choice inferInstance))
      have hb (x : T i) : Budget ((next x).sampling P C (A x)) (n-w i) := by
        apply ih x
        intro τ
        have hu := bound (Function.update τ i x)
        have he : complete c (Function.update τ i x) i = x := by simp [complete,hi]
        rw [he,← complete_push hi] at hu
        unfold A
        omega
      exact ((hc i).add (Budget.branches (P i) (fun x => (next x).sampling P C (A x)) hb)).mono
        (by omega)

include hc in
theorem trial_budget (t : Tree T β) (n : ℕ) (bound : ∀ τ, t.weight w τ ≤ n) :
    Budget (t.sampling P C []) n :=
  t.sampling_budget P C w hc [] n bound

end GraphicMI.Adaptive.Tree
