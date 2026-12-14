module

public import GraphicMI.Ram.FreshRisk

/-! # Total visits and actual rejection-sampling charges on a fresh-tape tree -/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM Sampling MeasureTheory
open scoped ENNReal

variable {ι β γ : Type*} {T : ι → Type*} {w : ι → ℕ} {n m : ℕ}

inductive Bound (w : ι → ℕ) : Tree T β → ℕ → Prop
  | ret (x : β) (n : ℕ) : Bound w (.ret x) n
  | ask {i : ι} {f : T i → Tree T β} {n : ℕ} (h : ∀ x, Bound w (f x) n) :
      Bound w (.ask i f) (w i+n)
  | mono {t : Tree T β} {n m : ℕ} (h : Bound w t n) (hle : n ≤ m) : Bound w t m

theorem Bound.bind {t : Tree T β} {f : β → Tree T γ} (h : Bound w t n)
    (hf : ∀ x, Bound w (f x) m) : Bound w (t.bind f) (n+m) := by
  induction h with
  | ret x n => exact (hf x).mono (Nat.le_add_left _ _)
  | ask h ih => rw [Nat.add_assoc]; exact .ask ih
  | mono h hle ih => exact ih.mono (Nat.add_le_add_right hle _)

theorem Bound.scale {t : Tree T β} {u : ι → ℕ} (h : Bound w t n)
    (k : ℕ) (hu : ∀ i, u i ≤ k*w i) : Bound u t (k*n) := by
  induction h with
  | ret _ _ => exact .ret _ _
  | ask h ih => rw [Nat.mul_add]; exact (Bound.ask ih).mono (Nat.add_le_add_right (hu _) _)
  | mono h hle ih => exact ih.mono (Nat.mul_le_mul_left _ hle)

variable [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (P : Source T)

noncomputable def visits (w : ι → ℕ) : Tree T β → Bits → ℕ
  | .ret _, _ => 0
  | .ask i f, ω => w i + visits w (f ((P i).value ω)) ((P i).rest ω)

theorem Bound.visits {t : Tree T β} (h : Bound w t n) (ω : Bits) : Fresh.visits P w t ω ≤ n := by
  induction h generalizing ω with
  | ret x n => exact Nat.zero_le _
  | ask h ih => exact Nat.add_le_add_left (ih _ _) _
  | mono h hle ih => exact (ih ω).trans hle

variable (C : ι → Cost)

noncomputable def sampling : Tree T β → Cost
  | .ret _ => fun _ => 0
  | .ask i f => fun ω => C i ω + sampling (f ((P i).value ω)) ((P i).rest ω)

variable [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

theorem Bound.budget {t : Tree T β} (h : Bound w t n) (hc : ∀ i, Budget (C i) (w i)) :
    Budget (sampling P C t) n := by
  induction h with
  | ret _ _ => exact Budget.zero _
  | ask h ih => exact (hc _).add (Budget.branches _ _ ih)
  | mono h hle ih => exact ih.mono hle

theorem estimate {t : Tree T (Option β)} {valid : β → Prop} {r N b : ℕ}
    (ha : All (fun x => ∀ y, x = some y → valid y) t)
    (hf : Bad P (N^(b+1)) r t (· = none)) (hr : r ≤ N)
    (hN : 2 ≤ N) (hb : 0 < b) (hc : Budget (sampling P C t) n) :
    Estimate (attempt P t) valid (sampling P C t) n (N^b) := by
  refine ⟨fun _ _ _ h => ha.read P h _ rfl, (failure hf).trans ?_, hN.trans (Nat.le_pow hb),hc⟩
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine (mul_le_mul_left (Nat.cast_le.mpr hr) _).trans_eq ?_
  rw [pow_succ,Nat.cast_mul,ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)),
    mul_left_comm,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),mul_one]

end GraphicMI.Ram.Fresh
