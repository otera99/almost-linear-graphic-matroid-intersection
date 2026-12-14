module

public import GraphicMI.Ram.RankOrder

/-! A linear pass over a sorted array of labels produces the score
array in original label order. -/

@[expose] public section

namespace GraphicMI.Ram.Rank
open WordRAM WordRAM.Sep WordRAM.Std

variable (q : Queries) (m : ℕ)

def scores : List ℕ := List.ofFn fun i : Fin m => rank q m i

def filled (xs : List ℕ) (i : ℕ) : List ℕ :=
  List.ofFn fun j : Fin m =>
    if j.val ∈ (order q m).take i then rank q m j.val else xs.getD j.val 0

@[simp] theorem filled_length (xs : List ℕ) (i : ℕ) : (filled q m xs i).length = m :=
  List.length_ofFn

theorem filled_zero (xs : List ℕ) (hx : xs.length = m) : filled q m xs 0 = xs := by
  refine List.ext_getElem (by simp [hx]) fun i _ hi => ?_
  simp [filled, List.getElem?_eq_getElem hi]

theorem filled_full (xs : List ℕ) : filled q m xs m = scores q m := by
  unfold filled scores
  apply congrArg List.ofFn
  funext i
  rw [List.take_of_length_le (order_length q m).le]
  exact ite_eq_left ((perm q m).mem_iff.mpr (List.mem_range.mpr i.isLt))

theorem filled_step (xs : List ℕ) (i : ℕ) (hi : i < m) :
    (filled q m xs i).set ((order q m)[i]'(by simpa using hi)) (current q m (i+1)) =
      filled q m xs (i+1) := by
  have hi' : i < (order q m).length := by simpa using hi
  rw [current_succ q m i hi]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.getElem_set]
  simp only [filled, List.getElem_ofFn, List.take_add_one,
    List.getElem?_eq_getElem hi', List.mem_append, Option.toList_some, List.mem_singleton]
  by_cases h : (order q m)[i] = j
  · subst j
    simp
  · simp [h, Ne.symm h]

wram_def fill (ask : ℕ) (a, b, m, size) {
  k := size
  prev := 0
  for i in 0 .. m {
    j := mem[a + i]
    tie := ask(j, prev)
    if tie == 0 {
      k := size - i
    }
    mem[b + j] := k
    prev := j
  }
  return 0
}

def fillSpec : OSpec Unit (List ℕ) where
  pre xs args _ := ⨆ (a : ℕ) (b : ℕ), ⌜args = [a, b, m, eligible q m] ∧ xs.length = m⌝ *
    Assn.list a (order q m) * Assn.list b xs * $ (50 * (m : ℤ) + 20)
  post _ args ds v ds' := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, m, eligible q m] ∧ v = 0 ∧ ds' = ds⌝ *
      Assn.list a (order q m) * Assn.list b (scores q m)

set_option maxHeartbeats 900000 in
theorem fill_meets (hq : Total q) {w : ℕ} {p : Program}
    (hw : 1 < 2 ^ w) (hp : p.procs[4]? = some (fill 5)) :
    OMeets (oracle q) w p 4 (fillSpec q m) := by
  have hO : (oracle q).call 4 = none := rfl
  have hcmp := cmp_meets q (p := p) hw
  have hlen := order_length q m
  sep_enter xs
  iterate 2 sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[a, b, m, eligible q m, current q m i, previous q m i, i, t.1, t.2], ds,
      i ≤ m, 38 * (m - i) + 5,
      [Assn.list a (order q m), Assn.list b (filled q m xs i)]⟩) with ⟨j, tie⟩
  · have hj := index_lt q m i hhi
    have hb := filled_length q m xs i
    have hstep := filled_step q m xs i hhi
    have hprev := previous_succ q m i hhi
    iterate 3 sep_step
    · have hchange := hq.change hhi (by
        intro hh
        have : (q.cmp (order q m)[i] (previous q m i)).toNat = 1 := Bool.toNat_eq_one.mpr hh
        rw [← hj_1, ← htie_1] at this
        omega)
      sep_run
      rw [hj_1, hk, ← hchange, hstep]
    · have hkeep := hq.keep hhi (by
        rw [← hj_1]
        cases he : q.cmp j_1 (previous q m i)
        · rw [he, Bool.toNat_false] at htie_1
          omega
        · rfl)
      sep_run
      rw [hj_1, ← hkeep, hstep]
  · sep_run
    exact filled_full q m xs
  · exact (filled_zero q m xs h).symm

end GraphicMI.Ram.Rank
