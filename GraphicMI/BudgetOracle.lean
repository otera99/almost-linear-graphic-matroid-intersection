module

public import GraphicMI.BudgetTime
public import GraphicMI.RealPackingTrial

/-!
# Coupling the binary-search oracle to actual packing attempts

Slot i contains a fresh mathematical tape for budget i+1. Only the
requested slots are inspected. Bounding the union of failures over
every slot avoids any need to condition on the queried budgets.
-/

@[expose] public section

namespace GraphicMI

namespace BudgetSearch

theorem search_congr {test alt : ℕ → Bool} {n l r : ℕ}
    (h : ∀ k ∈ (search test n l r).queries, test k = alt k) :
    search test n l r = search alt n l r := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    rw [search] at h
    rw [search, search]
    split
    next hg =>
      simp only [ite_eq_left hg] at h
      let k := (l + r) / 2
      have hk := h k (List.mem_cons_self ..)
      by_cases ht : test k = true
      · have ha := hk.symm.trans ht
        have hs : search test n l k = search alt n l k := by
          apply ih
          intro i hi
          exact h i (List.mem_cons_of_mem _ (by simpa only [show (l + r) / 2 = k from rfl,
            ht, ite_true] using hi))
        simp only [show (l + r) / 2 = k from rfl, ht, ha, ite_true, hs]
      · have ha : ¬alt k = true := fun h' => ht (hk.trans h')
        have hs : search test n k r = search alt n k r := by
          apply ih
          intro i hi
          simp only [show (l + r) / 2 = k from rfl, ite_eq_right ht] at h
          exact h i (List.mem_cons_of_mem _ hi)
        simp only [show (l + r) / 2 = k from rfl, ite_eq_right ht, ite_eq_right ha, hs]
    next => rfl

theorem query_bound (test : ℕ → Bool) (r : ℕ) (k : ℕ) (hk : k ∈ (run test r).queries) :
    0 < k ∧ k < r := by
  by_cases hr : 0 < r
  · exact (run_spec test (L := fun _ => True) (R := fun _ => True) trivial trivial hr
      (fun _ _ _ => by simp)).range k hk
  · simp [run, Nat.eq_zero_of_not_pos hr, search] at hk

end BudgetSearch

theorem Risk.any {Ω ι : Type*} [Fintype Ω] [Fintype ι] {M : ℕ} {p : ι → Ω → Prop}
    (h : ∀ i, Risk M 1 (p i)) : Risk M (Fintype.card ι) (fun τ => ∃ i, p i τ) := by
  classical
  suffices ∀ s : Finset ι, Risk M s.card (fun τ => ∃ i ∈ s, p i τ) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact Risk.never (by simp)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    apply (ih.add (h i)).mono
    rintro τ ⟨j, hj, hp⟩
    rcases Finset.mem_insert.mp hj with rfl | hs
    · exact .inr hp
    · exact .inl ⟨j, hs, hp⟩

namespace LGraph

set_option synthInstance.maxSize 1024

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  (G : LGraph V E) {N b : ℕ}

abbrev SearchTape (N b : ℕ) := (i : Fin N) → G.PackInput (i.val + 1) N (b + 1) 1

variable (hn : 2 * Fintype.card E ≤ N)

/-- Retrieve a maximum packing for budget j, or signal a retry. The
zero budget is always valid and costs no packing-oracle call. -/
noncomputable def budgetQuery (τ : G.SearchTape N b) : (j : ℕ) → Option (G.Packed j)
  | 0 => some ⟨∅, Blocks.empty G 0⟩
  | j + 1 => if hj : j < N then
      G.packingAttempt hn (Nat.succ_pos j) hj (fun _ => 1) (b+1) 1 (τ ⟨j, hj⟩)
    else none

noncomputable def answers (τ : G.SearchTape N b) (j : ℕ) : Finset E :=
  ((G.budgetQuery hn τ j).map Packed.labels).getD ∅

def Accessed (τ : G.SearchTape N b) (qs : List ℕ) : Prop :=
  ∀ j ∈ qs, G.budgetQuery hn τ j ≠ none

def AllSlots (τ : G.SearchTape N b) : Prop :=
  ∀ j, j ≤ N → G.budgetQuery hn τ j ≠ none

variable (hN : 2 ≤ N)

include hN in
theorem query_max (τ : G.SearchTape N b) {j : ℕ} {B : G.Packed j}
    (h : G.budgetQuery hn τ j = some B) : G.MaximumPacking j B.labels := by
  refine ⟨B.blocks.packing, ?_⟩
  intro I hi
  cases j with
  | zero =>
    rw [packing_zero_iff.mp hi]
    exact Nat.zero_le _
  | succ i =>
    rw [budgetQuery] at h
    split at h
    next hi' =>
      have ho := G.packing_exact hn (Nat.succ_pos i) hi' hN (a := fun _ => 1)
        (Nat.succ_pos b) le_rfl (by simp) (τ ⟨i, hi'⟩) h
      simpa using ho I hi
    next => contradiction

include hN in
/-- Fill failed or unrequested slots in the proof only. On every
successful query the ideal oracle agrees with the observed answer. -/
theorem ideal_answers (τ : G.SearchTape N b) :
    ∃ p : ℕ → Finset E, (∀ j, G.MaximumPacking j (p j)) ∧
      ∀ j, G.budgetQuery hn τ j ≠ none → G.answers hn τ j = p j := by
  obtain ⟨q, hq⟩ := G.exists_maximum_oracle
  let p : ℕ → Finset E := fun j =>
    ((G.budgetQuery hn τ j).map Packed.labels).getD (q j)
  refine ⟨p, ?_, ?_⟩
  · intro j
    unfold p
    cases he : G.budgetQuery hn τ j with
    | none => exact hq j
    | some B => exact G.query_max hn hN τ he
  · intro j hj
    unfold answers p
    cases he : G.budgetQuery hn τ j with
    | none => contradiction
    | some => rfl

include hN in
theorem slots_risk (b : ℕ) :
    Risk (N ^ (b+1)) N (fun τ : G.SearchTape N b => ¬G.AllSlots hn τ) := by
  let T := fun i : Fin N => G.PackInput (i.val + 1) N (b+1) 1
  let bad := fun i : Fin N => fun τ : G.SearchTape N b => G.budgetQuery hn τ (i.val + 1) = none
  have hb (i : Fin N) : Risk (N ^ (b+1)) 1 (bad i) := by
    let a := G.packingAttempt hn (Nat.succ_pos i.val) i.isLt (fun _ => 1) (b+1) 1
    have hg : Risk (N ^ (b+1)) 1 (fun t => a t = none) := by
      have hc := (G.packing_guarantee hn (Nat.succ_pos i.val) i.isLt hN (a := fun _ => 1)
        (Nat.succ_pos b) le_rfl (by simp)).counts 1
      rw [Restart.failed_prefixes, Fintype.card_fun, Fintype.card_fin,
        pow_one, pow_one, pow_one] at hc
      rw [Risk.iff_count, one_mul]
      exact hc
    have hp := Risk.project (Equiv.piSplitAt i T) hg
    unfold bad
    simp only [budgetQuery, dite_eq_left i.isLt]
    exact hp
  have hr := Risk.any hb
  rw [Fintype.card_fin] at hr
  apply hr.mono
  intro τ h
  unfold AllSlots at h
  push Not at h
  obtain ⟨j, hj, hfail⟩ := h
  cases j with
  | zero => simp [budgetQuery] at hfail
  | succ j => exact ⟨⟨j, hj⟩, hfail⟩

include hN in
theorem search_guarantee {X : Type*} {valid : X → Prop}
    {attempt : G.SearchTape N b → Option X} (hb : 0 < b)
    (hex : ∀ τ x, attempt τ = some x → valid x)
    (hok : ∀ τ, G.AllSlots hn τ → attempt τ ≠ none) :
    Restart.Guarantee attempt valid (N ^ b) := by
  refine Restart.guarantee _ _ (hN.trans (Nat.le_pow hb)) hex ?_
  have h := Risk.iff_count.mp ((G.slots_risk hn hN b).mono
    (Q := fun τ => attempt τ = none) (fun τ hfail hgood => hok τ hgood hfail))
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm N] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

end LGraph
end GraphicMI
