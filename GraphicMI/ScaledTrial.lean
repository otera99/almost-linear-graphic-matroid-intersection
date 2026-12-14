module

public import GraphicMI.ScaledRecovery
public import GraphicMI.ScaledUpdate
public import GraphicMI.PerturbationBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite random tapes for the scaled trials

A state can be a pair of spanning forests with their proofs. Each step
uses one fresh symbol indexing a pair of branch draws. The model records
the two projection maps from choices to the sets routed on the branches.
-/

@[expose] public section

namespace GraphicMI

variable {E X S : Type*} [DecidableEq E] {k l m t : ℕ} {α : ℝ}

/-- A fixed-objective trial. The two transition bounds are one-round
inequalities over the same finite alphabet, with no assumptions about
independence of the resulting states. -/
structure ScaledPlan (P : ScaledModel E X k l) (S : Type*) (w : X → ℤ) (α : ℝ) (m : ℕ) where
  init : S
  left : S → Finset E
  right : S → Finset E
  candidate : S → Finset X
  next : S → Fin m → S
  states : ∀ s, P.state₁ (left s) ∧ P.state₂ (right s)
  upper : ∀ s, P.valid (candidate s) ∧ ∀ J, P.legal J →
    (∑ e ∈ J, w e) ≤ ∑ e ∈ candidate s, w e
  update₁ : ∀ s e, (1 - α) * (k * (edgeIndicator (left s) e : ℝ)) +
    α * (edgeIndicator (P.left (candidate s)) e : ℝ) ≤
    k * mean (fun _ => 1 / (m : ℝ)) (fun j => edgeIndicator (left (next s j)) e)
  update₂ : ∀ s e, (1 - α) * (l * (edgeIndicator (right s) e : ℝ)) +
    α * (edgeIndicator (P.right (candidate s)) e : ℝ) ≤
    l * mean (fun _ => 1 / (m : ℝ)) (fun j => edgeIndicator (right (next s j)) e)

abbrev ScaledTape (t m : ℕ) := Fin (t + 1) → Fin m

namespace ScaledPlan

variable {P : ScaledModel E X k l} {w : X → ℤ} (Q : ScaledPlan P S w α m)

def state (ω : ScaledTape t m) : ℕ → S
  | 0 => Q.init
  | s + 1 =>
    let p := state ω s
    if hs : s ≤ t then Q.next p (ω ⟨s, Nat.lt_succ_of_le hs⟩) else p

def result (s : ℕ) (ω : ScaledTape t m) := Q.candidate (Q.state ω s)

theorem congr {ω ω' : ScaledTape t m} (s : ℕ)
    (h : ∀ i : Fin (t + 1), i.val < s → ω i = ω' i) :
    Q.state ω s = Q.state ω' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [state, state, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    by_cases hs : s ≤ t
    · simp only [hs, ↓reduceDIte, h ⟨s, Nat.lt_succ_of_le hs⟩ (Nat.lt_succ_self s)]
    · simp [hs]

theorem fresh (ω : ScaledTape t m) {s : ℕ} (hs : s ≤ t) (j : Fin m) :
    Q.state (Function.update ω ⟨s, Nat.lt_succ_of_le hs⟩ j) (s + 1) =
      Q.next (Q.state ω s) j := by
  have prev : Q.state (Function.update ω ⟨s, Nat.lt_succ_of_le hs⟩ j) s = Q.state ω s := by
    apply Q.congr
    intro i hi
    apply Function.update_of_ne
    rintro rfl
    exact (lt_irrefl s) hi
  rw [state, prev]
  simp only [hs, ↓reduceDIte, Function.update_self]

variable [Fintype E]

theorem marginal (hm : 0 < m) (t d : ℕ) (T : S → Finset E) (F : Finset X → Finset E)
    (h : ∀ s e, (1 - α) * (d * (edgeIndicator (T s) e : ℝ)) +
        α * (edgeIndicator (F (Q.candidate s)) e : ℝ) ≤
        d * mean (fun _ => 1 / (m : ℝ)) (fun j => edgeIndicator (T (Q.next s j)) e)) :
    ScaledUpdate (fun _ : ScaledTape t m => 1 / (Fintype.card (ScaledTape t m) : ℝ)) α t d
      (fun s ω => T (Q.state ω s)) (fun s ω => F (Q.result s ω)) := by
  let p := 1 / (Fintype.card (ScaledTape t m) : ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have coord (s : ℕ) (hs : s ≤ t) (e : E) :
      (1 - α) * (d * mean (fun _ => p) (fun ω : ScaledTape t m => edgeIndicator (T (Q.state ω s)) e)) +
        α * mean (fun _ => p) (fun ω : ScaledTape t m => edgeIndicator (F (Q.result s ω)) e) ≤
      d * mean (fun _ => p) (fun ω : ScaledTape t m => edgeIndicator (T (Q.state ω (s + 1))) e) := by
    rw [← mean_overwrite hm p ⟨s, Nat.lt_succ_of_le hs⟩
      (fun ω : ScaledTape t m => edgeIndicator (T (Q.state ω (s + 1))) e)]
    rw [mean, mean, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    simp only [Q.fresh ω hs, result]
    convert mul_le_mul_of_nonneg_left (h (Q.state ω s) e) hp using 1 <;> ring
  intro u hu s hs
  simp only [score_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simpa only [p, edgeIndicator, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (coord s hs e) (Int.cast_nonneg (hu e) : (0 : ℝ) ≤ (u e : ℝ))

omit [DecidableEq E] [Fintype E] in
theorem tape_mass (t : ℕ) (hm : 0 < m) :
    ∑ _ω : ScaledTape t m, 1 / (Fintype.card (ScaledTape t m) : ℝ) = 1 := by
  have : Nonempty (ScaledTape t m) := ⟨fun _ => ⟨0, hm⟩⟩
  have hn : (Fintype.card (ScaledTape t m) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable [Fintype X] [DecidableEq X]

theorem recovery (hm : 0 < m) (ha : 0 < α) (ha1 : α ≤ 1) (t : ℕ)
    (I : Finset X) (hI : P.legal I)
    (hmax : ∀ J, P.legal J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e) :
    α * mean (fun _ => 1 / (Fintype.card (ScaledTape t m) : ℝ))
      (fun ω : ScaledTape t m => if Q.result t ω = I then 0 else 1) ≤
      (Fintype.card X : ℝ) * ((1 - α) ^ (t + 1) * ((∑ e ∈ I, w e : ℤ) : ℝ)) := by
  exact P.recovery w I hI hmax _ (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (tape_mass t hm) α ha ha1 t
    (fun s ω => Q.left (Q.state ω s)) (fun s ω => Q.right (Q.state ω s)) Q.result
    (fun _ _ _ => Q.states _) (fun _ _ _ => Q.upper _)
    (Q.marginal hm t k Q.left P.left Q.update₁) (Q.marginal hm t l Q.right P.right Q.update₂)

end ScaledPlan
end GraphicMI
