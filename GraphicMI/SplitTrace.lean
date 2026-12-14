module

public import GraphicMI.SplitRecursion
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A sequential schedule for the split calls. Every branch is charged,
including the empty requests and calls made on unsuccessful tapes. -/

@[expose] public section
namespace GraphicMI.LGraph

structure Query (E Ω : Type*) (K : ℕ) where
  edges : Finset E
  k : ℕ
  lower : 2 ≤ k
  upper : k ≤ K
  a : E → ℤ
  sample : Ω

variable {V E Ω : Type*} [DecidableEq E] [Fintype Ω] {G : LGraph V E}
  {S : Finset E} {K M k A n : ℕ} {a : E → ℤ}

namespace Query

def size (q : Query E Ω K) := q.edges.card + 1

def answer (q : Query E Ω K) (Q : G.SplitOracle Ω K M A) :=
  Q.call q.edges q.k q.lower q.upper q.a q.sample

end Query

namespace SplitOracle

variable (Q : G.SplitOracle Ω K M A)

/-- The same schedule serves the weighted root and each unit-profit subtree. -/
def trace : (n : ℕ) → Finset E → ℕ → (E → ℤ) → (Fin n → Ω) → List (Query E Ω K)
  | 0, _, _, _, _ => []
  | n+1, S, k, a, τ =>
    if h : 2 ≤ k ∧ k ≤ K then
      let q : Query E Ω K := ⟨S,k,h.1,h.2,a,τ 0⟩
      let Z := q.answer Q
      q :: (trace n Z.left (k / 2) (fun _ => 1) (Fin.tail τ) ++
        trace n Z.right (k - k / 2) (fun _ => 1) (Fin.tail τ))
    else []

theorem trace_size (n : ℕ) (S : Finset E) (k : ℕ) (a : E → ℤ) (τ : Fin n → Ω) :
    ((Q.trace n S k a τ).map Query.size).sum ≤ n * S.card + (k - 1) := by
  induction n generalizing S k a with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace]
    split
    next h =>
      let Z := Q.call S k h.1 h.2 a (τ 0)
      have hcard := Finset.card_le_card Z.inside
      rw [Finset.card_union_of_disjoint Z.disjoint] at hcard
      have hle := Nat.mul_le_mul_left n hcard
      rw [Nat.mul_add] at hle
      have hl := ih Z.left (k/2) (fun _ => 1) (Fin.tail τ)
      have hr := ih Z.right (k-k/2) (fun _ => 1) (Fin.tail τ)
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        Query.size, Query.answer, Nat.succ_mul]
      unfold Z at hl hr hle
      omega
    next => simp

theorem trace_profits (hA : 1 ≤ A) (ha : ∀ e, (a e).natAbs ≤ A)
    (τ : Fin n → Ω) : ∀ q ∈ Q.trace n S k a τ, ∀ e, (q.a e).natAbs ≤ A := by
  have hu : ∀ _ : E, (1 : ℤ).natAbs ≤ A := fun _ => hA
  induction n generalizing S k a with
  | zero => simp [trace]
  | succ n ih =>
    intro q hq
    rw [trace] at hq
    split at hq
    next =>
      obtain hq|hq := List.mem_cons.mp hq
      · subst q; exact ha
      · exact (List.mem_append.mp hq).elim (ih hu _ _) (ih hu _ _)
    next => simp at hq

/-- The transcript contains every answer on which the computed lists depend. -/
theorem descend_congr (Q' : G.SplitOracle Ω K M A) (τ : Fin n → Ω)
    (h : ∀ q ∈ Q.trace n S k (fun _ => 1) τ, q.answer Q = q.answer Q') :
    Q.descend n S k τ = Q'.descend n S k τ := by
  induction n generalizing S k with
  | zero => rfl
  | succ n ih =>
    by_cases hk : 2 ≤ k ∧ k ≤ K
    · rw [trace,dite_eq_left hk] at h
      let q : Query E Ω K := ⟨S,k,hk.1,hk.2,fun _ => 1,τ 0⟩
      have he : Q.call S k hk.1 hk.2 (fun _ => 1) (τ 0) =
          Q'.call S k hk.1 hk.2 (fun _ => 1) (τ 0) := h q List.mem_cons_self
      have hl := ih (S := (q.answer Q).left) (k := k/2) (Fin.tail τ)
        (fun i hi => h i (List.mem_cons_of_mem _ (List.mem_append_left _ hi)))
      have hr := ih (S := (q.answer Q).right) (k := k-k/2) (Fin.tail τ)
        (fun i hi => h i (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
      simp only [q,Query.answer] at hl hr
      rw [descend,descend,dite_eq_left hk,dite_eq_left hk, ← he]
      exact congrArg₂ (assemble (q.answer Q)) hl hr
    · rw [descend,descend,dite_eq_right hk,dite_eq_right hk]

theorem root_congr [Fintype E] (Q' : G.SplitOracle Ω K M A) (hk : 2 ≤ k) (hK : k ≤ K)
    (τ : Fin (n+1) → Ω)
    (h : ∀ q ∈ Q.trace (n+1) Finset.univ k a τ, q.answer Q = q.answer Q') :
    Q.root hk hK a n τ = Q'.root hk hK a n τ := by
  rw [trace,dite_eq_left (And.intro hk hK)] at h
  let q : Query E Ω K := ⟨Finset.univ,k,hk,hK,a,τ 0⟩
  have he : Q.call Finset.univ k hk hK a (τ 0) =
      Q'.call Finset.univ k hk hK a (τ 0) := h q List.mem_cons_self
  have hl := Q.descend_congr Q' (S := (q.answer Q).left) (k := k/2) (Fin.tail τ)
    (fun i hi => h i (List.mem_cons_of_mem _ (List.mem_append_left _ hi)))
  have hr := Q.descend_congr Q' (S := (q.answer Q).right) (k := k-k/2) (Fin.tail τ)
    (fun i hi => h i (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
  simp only [q,Query.answer] at hl hr
  unfold root
  rw [← he]
  dsimp only
  rw [hl,hr]

end SplitOracle
end GraphicMI.LGraph
