module

public import GraphicMI.Ram.DenseIndex
public import GraphicMI.Ram.RestrictPack

/-!
# Dense IDs by a single Word RAM pass

A nonzero source cell is occupied. Its new ID is one plus the number
of occupied cells before it. A zero source cell receives zero.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Prefix

open WordRAM WordRAM.Sep WordRAM.Std

wram_def scan (n,src,out) {
  k := 0
  for i in 0 .. n {
    if mem[src+i] {
      k := k+1
      mem[out+i] := k
    } else {
      mem[out+i] := 0
    }
  }
  return k
}

variable {n : ℕ} (a : Fin n → ℕ)

def kept (i : ℕ) := ((List.finRange n).take i).filter fun x => decide (a x ≠ 0)

def count (i : ℕ) := (kept a i).length

def rank (x : Fin n) := if a x = 0 then 0 else count a x.val + 1

def indices := List.ofFn (rank a)

theorem kept_succ (i : ℕ) (hi : i < n) :
    kept a (i+1) = if a ⟨i,hi⟩ = 0 then kept a i else kept a i ++ [⟨i,hi⟩] := by
  unfold kept
  rw [List.take_add_one,List.getElem?_eq_getElem (by simpa using hi),List.filter_append]
  split <;> simp_all

@[simp] theorem count_zero : count a 0 = 0 := by simp [count,kept]

theorem count_le (i : ℕ) : count a i ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

theorem count_skip (i : ℕ) (hi : i < n) (hx : a ⟨i,hi⟩ = 0) :
    count a (i+1) = count a i := by simp [count,kept_succ a i hi,hx]

theorem count_hit (i : ℕ) (hi : i < n) (hx : a ⟨i,hi⟩ ≠ 0) :
    count a (i+1) = count a i + 1 := by simp [count,kept_succ a i hi,hx]

theorem full : kept a n = (List.finRange n).filter fun x => decide (a x ≠ 0) := by
  simp [kept,List.take_of_length_le]

theorem at_hit {x : Fin n} (hx : a x ≠ 0) :
    ∃ h : count a x.val < (kept a n).length, (kept a n)[count a x.val] = x := by
  let ds := ((List.finRange n).drop (x.val+1)).filter fun i => decide (a i ≠ 0)
  have h : kept a n = (kept a x.val ++ [x]) ++ ds := by
    rw [full,← List.take_append_drop (x.val+1) (List.finRange n),List.filter_append]
    change kept a (x.val+1) ++ ds = _
    rw [kept_succ a x.val x.isLt,ite_eq_right hx]
  have hl : count a x.val < (kept a n).length := by rw [h]; simp [count]
  refine ⟨hl,?_⟩
  simp only [h,count]
  rw [List.getElem_append_left (by simp),List.getElem_append_right le_rfl]
  simp

theorem position {α : Type*} (j : α ≃ Fin n) {xs : List α} (hn : xs.Nodup)
    (he : xs = (kept a n).map j.symm) {x : α} (hx : a (j x) ≠ 0) :
    rank a (j x) = DenseIndex.position j xs x + 1 := by
  obtain ⟨hl,hk⟩ := at_hit a hx
  have hi : count a (j x).val < xs.length := by rw [he,List.length_map]; exact hl
  have hs := DenseIndex.exact_position j xs hn _ hi
  have hg : xs[count a (j x).val] = x := by
    subst xs
    rw [List.getElem_map,hk,j.symm_apply_apply]
  rw [hg] at hs
  rw [rank,ite_eq_right hx,hs]

theorem rank_le (x : Fin n) : rank a x ≤ count a n := by
  unfold rank
  split
  · exact Nat.zero_le _
  · exact (at_hit a ‹_›).choose

@[simp] theorem indices_length : (indices a).length = n := List.length_ofFn

def spec : Spec (List ℕ) where
  pre := fun xs args => ⨆ (src : ℕ) (out : ℕ), ⌜args = [n,src,out] ∧ xs.length = n⌝ *
    Assn.list src (List.ofFn a) * Assn.list out xs
  post := fun _ args r => ⨆ (src : ℕ) (out : ℕ), ⌜args = [n,src,out] ∧ r = count a n⌝ *
    Assn.list src (List.ofFn a) * Assn.list out (indices a)

set_option maxHeartbeats 800000 in
theorem scan_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : n < 2^w)
    (hp : p.procs[f]? = some scan) :
    Meets w p f ((spec a).withCost fun _ _ => 52*n+16) := by
  have hl := indices_length a
  have ha : (List.ofFn a).length = n := List.length_ofFn
  sep_enter xs
  sep_step
  sep_for fun i => ⟨[n,src,out,count a i,i],i ≤ n,40*(n-i)+5,
    [Assn.list src (List.ofFn a),Assn.list out ((indices a).take i ++ xs.drop i)]⟩
  · have hc := count_le a i
    sep_step
    · have hh : a ⟨i,hhi⟩ ≠ 0 := by simpa using hcond
      have he := count_hit a i hhi hh
      sep_run
      exact set_take_append_drop (by omega) (by omega) (by simp [indices,rank,hh,hk])
    · have hh : a ⟨i,hhi⟩ = 0 := by simpa using hcond
      have he := count_skip a i hhi hh
      sep_run
      exact set_take_append_drop (by omega) (by omega) (by simp [indices,rank,hh])
  · sep_run
    exact take_append_drop_eq hl.le h.le

end GraphicMI.Ram.CentroidRoots.Prefix
