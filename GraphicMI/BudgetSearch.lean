module

public import Mathlib.Data.Nat.Log

/-!
# Binary search with an explicit list of packing queries

The oracle value `true` moves the right endpoint. The proof requires
only endpoint invariants, so it applies both to a least feasible budget
and to a greatest feasible budget.
-/

@[expose] public section

namespace GraphicMI.BudgetSearch

structure Result where
  lo : ℕ
  hi : ℕ
  queries : List ℕ

def search (test : ℕ → Bool) : ℕ → ℕ → ℕ → Result
  | 0, l, r => ⟨l, r, []⟩
  | n + 1, l, r =>
    if l + 1 < r then
      let k := (l + r) / 2
      let next := if test k then search test n l k else search test n k r
      { next with queries := k :: next.queries }
    else ⟨l, r, []⟩

variable (test : ℕ → Bool) {L R : ℕ → Prop}

structure Spec (L R : ℕ → Prop) (l r fuel : ℕ) (result : Result) : Prop where
  lower : L result.lo
  upper : R result.hi
  adjacent : result.hi = result.lo + 1
  calls : result.queries.length ≤ fuel
  range : ∀ k ∈ result.queries, l < k ∧ k < r

/-- The two endpoint certificates suffice, without any additional
monotonicity hypothesis on the oracle. -/
theorem spec {l r fuel : ℕ} (hl : L l) (hr : R r) (hlt : l < r) (hgap : r - l ≤ 2 ^ fuel)
    (oracle : ∀ k, l < k → k < r → if test k then R k else L k) :
    Spec L R l r fuel (search test fuel l r) := by
  induction fuel generalizing l r with
  | zero =>
    rw [Nat.pow_zero] at hgap
    exact ⟨hl, hr, by change r = l + 1; omega, by simp [search], by simp [search]⟩
  | succ n ih =>
    rw [search]
    split
    next h =>
      let k := (l + r) / 2
      have h₁ : l < k := by unfold k; omega
      have h₂ : k < r := by unfold k; omega
      rw [Nat.pow_succ] at hgap
      have hk := oracle k h₁ h₂
      by_cases ht : test k = true
      · rw [ite_eq_left ht] at hk
        have hmid : k - l ≤ 2 ^ n := by unfold k; omega
        have hs := ih hl hk h₁ hmid (fun i hi hj => oracle i hi (hj.trans h₂))
        simp only [show (l + r) / 2 = k from rfl, ht, ite_true]
        refine ⟨hs.lower, hs.upper, hs.adjacent, Nat.succ_le_succ hs.calls, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨h₁, h₂⟩
        · exact ⟨(hs.range i hi).1, (hs.range i hi).2.trans h₂⟩
      · rw [ite_eq_right ht] at hk
        have hmid : r - k ≤ 2 ^ n := by unfold k; omega
        have hs := ih hk hr h₂ hmid (fun i hi hj => oracle i (h₁.trans hi) hj)
        simp only [show (l + r) / 2 = k from rfl, ite_eq_right ht]
        refine ⟨hs.lower, hs.upper, hs.adjacent, Nat.succ_le_succ hs.calls, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨h₁, h₂⟩
        · exact ⟨h₁.trans (hs.range i hi).1, (hs.range i hi).2⟩
    next h =>
      exact ⟨hl, hr, by change r = l + 1; omega, by simp, by simp⟩

def run (test : ℕ → Bool) (r : ℕ) := search test (Nat.clog 2 r) 0 r

theorem run_spec {r : ℕ} (hl : L 0) (hr : R r) (hpos : 0 < r)
    (oracle : ∀ k, 0 < k → k < r → if test k then R k else L k) :
    Spec L R 0 r (Nat.clog 2 r) (run test r) :=
  spec test hl hr hpos (Nat.le_pow_clog (by decide) r) oracle

end GraphicMI.BudgetSearch
