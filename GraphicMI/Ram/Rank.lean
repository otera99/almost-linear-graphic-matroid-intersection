module

public import GraphicMI.Ram.RankLog
public import GraphicMI.Ram.RankRuns
public import GraphicMI.Ram.RankScores

/-!
# Theorem 3, comparison preprocessing on the oracle Word RAM

One fixed deterministic program handles both variants. Every operation
of its oracle returns one Boolean, obtained by a single comparison or
a constant. The input words store the initial label positions 0 to m-1.
An output array in the same order represents the exact scores. Score 0
is reserved for the negative weight penalty, so the raw words also
directly provide the nonnegative clipped objective.
-/

@[expose] public section

namespace GraphicMI.Ram.Rank

open WordRAM

def steps (m : ℕ) := 281 * m * Nat.clog 2 m + 672*m + 403

theorem bits_le (m : ℕ) : wordSize 2 (List.range m) ≤ 2 * (Nat.log 2 (m + 2) + 2) := by
  have hmax : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ m) → xs.foldr max 0 ≤ m := by
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact max_le (h x List.mem_cons_self) (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))
  have hr := hmax (List.range m) (fun x hx => (List.mem_range.mp hx).le)
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hlt : (List.range m).length + (List.range m).foldr max 0 + 2 <
      2 ^ (Nat.log 2 (m+2) + 1 + 1) := by rw [List.length_range, pow_succ]; omega
  unfold wordSize
  apply Nat.mul_le_mul_left
  exact Nat.log_lt_of_lt_pow (by omega) hlt

def Computes (q : Queries) (m : ℕ) (ω : ℕ → Bool) (out : List ℕ) : Prop :=
  let xs := List.range m
  let w := wordSize 2 xs
  ∃ t log, RunsToO (oracle q) w prog () xs ω out () t ∧
    RunsToO (oracle q).withLog w prog ((),[]) xs ω out ((),log) t ∧
    log.length ≤ t ∧ t ≤ steps m

theorem computes (q : Queries) (m : ℕ) (hq : Total q) (ω : ℕ → Bool) :
    Computes q m ω (scores q m) := by
  obtain ⟨t, hr, ht⟩ := runs_wordSize q m hq ω
  obtain ⟨log, hl, hc⟩ := log_runsTo hr
  exact ⟨t, log, hr, hl, hc, ht⟩

variable {E : Type*} [Fintype E] {m : ℕ} (f : Fin m ≃ E) (a : E → ℝ) (ω : ℕ → Bool)

theorem cost_scores :
    ∃ out, Computes (costs f a) m ω out ∧ out.length = m ∧
      ∀ i : Fin m, (out.getD i.val 0 : ℤ) = costScore a (f i) := by
  refine ⟨scores (costs f a) m, computes _ _ (costs_total f a) ω, List.length_ofFn, ?_⟩
  intro i
  rw [List.getD_eq_getElem _ _ (by simp [scores])]
  simpa only [scores, List.getElem_ofFn] using rank_cost f a i

theorem weight_scores :
    ∃ out, Computes (weights f a) m ω out ∧ out.length = m ∧
      ∀ i : Fin m, decode (out.getD i.val 0) = weightScore a (f i) ∧
        (out.getD i.val 0 : ℤ) = clippedScore a (f i) := by
  refine ⟨scores (weights f a) m, computes _ _ (weights_total f a) ω, List.length_ofFn, ?_⟩
  intro i
  rw [List.getD_eq_getElem _ _ (by simp [scores])]
  simpa only [scores, List.getElem_ofFn] using And.intro (decode_weight f a i) (rank_weight f a i)

end GraphicMI.Ram.Rank
