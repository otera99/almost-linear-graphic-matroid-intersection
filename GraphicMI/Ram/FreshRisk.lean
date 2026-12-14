module

public import GraphicMI.Ram.FreshTree

/-! # Failure bounds without assuming that the request sequence is fixed -/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM Sampling MeasureTheory Restart
open scoped ENNReal

variable {ι β γ : Type*} {T : ι → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] (P : Source T)

noncomputable def prob (t : Tree T β) (B : β → Prop) := coins {ω | B (online P t ω)}

theorem measurable (t : Tree T β) (B : β → Prop) :
    MeasurableSet {ω | B (online P t ω)} := by
  induction t with
  | ret x => by_cases h : B x <;> simp [online,h]
  | ask i f ih =>
    exact (branch_law (P i) (fun x => {ω | B (online P (f x) ω)}) ih).1

theorem prob_ask (i : ι) (f : T i → Tree T β) (B : β → Prop) :
    prob P (.ask i f) B = ∑ x, uniform (T i) {x} * prob P (f x) B :=
  (branch_law (P i) (fun x => {ω | B (online P (f x) ω)}) (fun x => measurable P (f x) B)).2

omit [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] in
theorem ret_zero {x : β} {B : β → Prop} (h : ¬ B x) : prob P (.ret x) B = 0 := by
  simp [prob,online,h]

theorem bind_le (t : Tree T β) {f : β → Tree T γ} (B : β → Prop) (C : γ → Prop)
    {s : ℝ≥0∞} (hf : ∀ x, ¬ B x → prob P (f x) C ≤ s) :
    prob P (t.bind f) C ≤ prob P t B + s := by
  induction t with
  | ret x =>
    by_cases h : B x
    · have hu : prob P (.ret x) B = 1 := by simp [prob,online,h]
      rw [hu]
      exact (prob_le_one (μ := coins)).trans (self_le_add_right _ _)
    · exact (hf x h).trans (self_le_add_left _ _)
  | ask i next ih =>
    rw [Tree.bind,prob_ask,prob_ask]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_right (ih x) (uniform (T i) {x})).trans ?_
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    have h : (∑ x, uniform (T i) {x}) = 1 := by simp
    rw [h,one_mul]

theorem risk_unit {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {M : ℕ} {B : α → Prop} (h : Risk M 1 B) :
    uniform α {x | B x} ≤ (M : ℝ≥0∞)⁻¹ := by
  classical
  let a (x : α) : Option Unit := if B x then none else some ()
  have he (x : α) : a x = none ↔ B x := by simp [a]
  have hu : (Finset.univ.filter (fun x => a x = none)).card * M ≤ Fintype.card α := by
    simpa [he] using Risk.iff_count.mp h
  simpa only [he] using uniform_reject a hu

def Bad (M r : ℕ) (t : Tree T β) (B : β → Prop) : Prop :=
  prob P t B ≤ (r : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹

variable {M r s : ℕ} {C : γ → Prop} {B : β → Prop}

omit [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] in
theorem never {x : β} (h : ¬ B x) : Bad P M r (.ret x) B := by
  unfold Bad
  rw [ret_zero P h]
  exact bot_le

variable {P}

theorem Bad.bind {t : Tree T β} {f : β → Tree T γ} (ht : Bad P M r t B)
    (hf : ∀ x, ¬ B x → Bad P M s (f x) C) : Bad P M (r+s) (t.bind f) C := by
  unfold Bad
  rw [Nat.cast_add,add_mul]
  exact (bind_le P t B C hf).trans (add_le_add_left ht _)

omit [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] in
theorem Bad.rewrite {t : Tree T β} (h : Bad P M r t B) (e : r = s) :
    Bad P M s t B := e ▸ h

theorem ask {i : ι} {f : T i → Tree T β} {E : T i → Prop}
    (h : Risk M 1 E) (hf : ∀ x, ¬ E x → Bad P M s (f x) B) :
    Bad P M (1+s) (.ask i f) B := by
  have ha : Bad P M 1 (.ask i Tree.ret) E := by
    unfold Bad prob
    rw [Nat.cast_one,one_mul]
    have he := Measure.map_apply (μ := coins) (P i).measurable_value
      ((Set.toFinite {x | E x}).measurableSet)
    rw [(P i).value_law] at he
    exact he.symm.le.trans (risk_unit h)
  exact ha.bind hf

theorem failure {t : Tree T (Option β)} (h : Bad P M r t (· = none)) :
    coins (attempt P t).failed ≤ (r : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
  rw [Attempt.failed_eq _ (online P t) (fun _ _ _ he => agrees P he)]
  exact h

end GraphicMI.Ram.Fresh
