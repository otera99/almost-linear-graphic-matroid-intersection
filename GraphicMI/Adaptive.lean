module

public import GraphicMI.SequentialStream
import Mathlib.Data.Fintype.BigOperators

/-!
# Adaptive sampling from a virtual heterogeneous table

An algorithm asks for one cell and branches on its value. Its online
execution retains only the list of previously sampled cells. A cached
answer consumes no coins. A new cell consumes exactly the next prefix.
We compare the distributions of arbitrary predicates of the result,
including the whole ordered transcript of keys and answers.
-/

@[expose] public section

namespace GraphicMI.Adaptive

open MeasureTheory WordRAM Restart
open scoped ENNReal

universe u v z z'
variable {ι : Type u} {T : ι → Type v} {β : Type z} {γ : Type z'}

abbrev Table (T : ι → Type v) := (i : ι) → T i
abbrev Cache (T : ι → Type v) := List (Σ i, T i)

inductive Tree (T : ι → Type v) (β : Type z) where
  | ret (x : β)
  | ask (i : ι) (next : T i → Tree T β)

namespace Tree

def bind : Tree T β → (β → Tree T γ) → Tree T γ
  | .ret x, f => f x
  | .ask i next, f => .ask i (fun x => (next x).bind f)

def eval : Tree T β → Table T → β
  | .ret x, _ => x
  | .ask i next, τ => (next (τ i)).eval τ

theorem eval_bind (t : Tree T β) (f : β → Tree T γ) (τ : Table T) :
    (t.bind f).eval τ = (f (t.eval τ)).eval τ := by
  induction t with
  | ret => rfl
  | ask i next ih => exact ih (τ i)

/-- Keep all answers, even repeated accesses to the same cell. -/
def logged : Tree T β → Tree T (β × Cache T)
  | .ret x => .ret (x, [])
  | .ask i next => .ask i fun x => (next x).logged.bind
      (fun p => .ret (p.1, ⟨i,x⟩ :: p.2))

theorem logged_result (t : Tree T β) (τ : Table T) : (t.logged.eval τ).1 = t.eval τ := by
  induction t with
  | ret => rfl
  | ask i next ih =>
    rw [logged,eval,eval_bind]
    exact ih (τ i)

theorem logged_values (t : Tree T β) (τ : Table T) :
    ∀ p ∈ (t.logged.eval τ).2, p.2 = τ p.1 := by
  induction t with
  | ret => simp [logged,eval]
  | ask i next ih =>
    rw [logged,eval,eval_bind,eval]
    exact fun p h => (List.mem_cons.mp h).elim (fun he => he ▸ rfl) (ih _ p)

end Tree

variable [DecidableEq ι]

def lookup : Cache T → (i : ι) → Option (T i)
  | [], _ => none
  | ⟨j,x⟩ :: c, i => if h : j = i then some (h ▸ x) else lookup c i

def complete (c : Cache T) (τ : Table T) : Table T := fun i => (lookup c i).getD (τ i)

theorem complete_push {c : Cache T} {i : ι} (hi : lookup c i = none)
    (x : T i) (τ : Table T) :
    complete (⟨i,x⟩ :: c) τ = complete c (Function.update τ i x) := by
  funext j
  by_cases he : i = j
  · subst j
    simp [complete,lookup,hi]
  · simp [complete,lookup,he,Ne.symm he]

variable [Fintype ι] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def swapCell (T : ι → Type v) (i : ι) : (T i × Table T) ≃ (T i × Table T) :=
  let f := fun p : T i × Table T => (p.2 i, Function.update p.2 i p.1)
  have hinv : Function.Involutive f := by
    rintro ⟨x,τ⟩
    simp [f]
  ⟨f,f,hinv,hinv⟩

open Classical in
noncomputable def charge (P : Prop) : ℝ≥0∞ := if P then 1 else 0

theorem count {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (B : D → Prop) :
    uniform D {x | B x} = (∑ x, charge (B x)) * (Fintype.card D : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniform, Measure.uniformOfFinset_apply, Finset.card_univ, Finset.card_filter, div_eq_mul_inv]
  simp [charge]

variable [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

/-- Exchanging a fresh symbol with the corresponding cell of a full
uniform table is a permutation, hence preserves the distribution. -/
theorem resample (i : ι) (B : Table T → Prop) :
    (∑ x : T i, uniform (T i) {x} * uniform (Table T) {τ | B (Function.update τ i x)}) =
      uniform (Table T) {τ | B τ} := by
  have hswap : (∑ x : T i, ∑ τ : Table T, charge (B (Function.update τ i x))) =
      ∑ _x : T i, ∑ τ : Table T, charge (B τ) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact (swapCell T i).sum_comp (fun p => charge (B p.2))
  have hx (x : T i) : uniform (T i) {x} = (Fintype.card (T i) : ℝ≥0∞)⁻¹ :=
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)
  simp only [hx,count,← Finset.mul_sum,← Finset.sum_mul,hswap,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

abbrev Source (T : ι → Type v) [∀ i, Fintype (T i)] := (i : ι) → PrefixSampler (T i)

variable (P : Source T)

namespace Tree

noncomputable def online : Tree T β → Cache T → Bits → β
  | .ret x, _, _ => x
  | .ask i next, c, ω =>
    match lookup c i with
    | some x => (next x).online c ω
    | none =>
        let x := (P i).value ω
        (next x).online (⟨i,x⟩ :: c) ((P i).rest ω)

end Tree
end GraphicMI.Adaptive
