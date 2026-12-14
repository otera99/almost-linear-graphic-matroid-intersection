module

public import GraphicMI.Ram.CompactPairs
public import GraphicMI.Ram.CompactCount

/-! Return compact indices to their original slots in one pass. -/

@[expose] public section

namespace GraphicMI.Ram.Compact
open WordRAM WordRAM.Sep WordRAM.Std

variable {l : ℕ} (key : Fin l → ℕ)

def written (i : ℕ) :=
  List.ofFn fun j => if j ∈ slots key i then number key (key j) else key j

@[simp] theorem written_length (i : ℕ) : (written key i).length = l := List.length_ofFn
@[simp] theorem written_zero : written key 0 = List.ofFn key := by simp [written]
@[simp] theorem written_full : written key l = compacted key := by simp [written, compacted]

theorem written_step (i : Fin l) :
    (written key i.val).set (permute key i).val (count key (i.val+1) - 1) =
      written key (i.val+1) := by
  rw [count_succ, Nat.add_sub_cancel]
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have hlt : j < l := by simpa using hj
  simp only [List.getElem_set, written, List.getElem_ofFn, slots_succ, Finset.mem_insert]
  by_cases h : (permute key i).val = j
  · subst j
    simp
  · have hne : (⟨j,hlt⟩ : Fin l) ≠ permute key i := fun he => h (congrArg Fin.val he.symm)
    simp [h, hne]

wram_def scatter (a, l, d) {
  n := 0
  last := 0
  for i in 0 .. l {
    x := mem[a + i * 2]
    j := mem[a + (i * 2 + 1)]
    if i == 0 {
      n := 1
    } else {
      if last < x {
        n := n + 1
      }
    }
    mem[d + j] := n - 1
    last := x
  }
  return n
}

def scatterSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (d : ℕ), ⌜args = [a,l,d]⌝ * Assn.list a (sorted key).flatten *
    Assn.list d (List.ofFn key) * $ (75 * (l : ℤ) + 30)
  post _ args v := ⨆ (a : ℕ) (d : ℕ),
    ⌜args = [a,l,d] ∧ v = (names key).card⌝ * Assn.list d (compacted key)

set_option maxHeartbeats 1000000 in
theorem scatter_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some scatter) : Meets w p f (scatterSpec key) := by
  have hflat := sorted_flat key
  sep_enter
  iterate 2 sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[a, l, d, count key i, lastKey key i, i, t.1, t.2], i ≤ l,
      60 * (l-i) + 6, [Assn.list a (sorted key).flatten,
        Assn.list d (written key i)]⟩) with ⟨x,j⟩
  · have hlen := written_length key i
    have hn := count_le key (i+1)
    have hprev := lastKey_succ key ⟨i,hhi⟩
    have hwrite := written_step key ⟨i,hhi⟩
    iterate 2 sep_step
    have hx' : x_1 = key (permute key ⟨i,hhi⟩) := hx_1.trans (sorted_get key i hhi 0 (by decide))
    have hj' : j_1 = (permute key ⟨i,hhi⟩).val := hj_1.trans (sorted_get key i hhi 1 (by decide))
    have hj : j_1 < l := hj'.trans_lt (Fin.isLt _)
    sep_step
    · have hfirst := count_first key ⟨i,hhi⟩ hcond
      sep_run
      · rw [hj']
        rw [hfirst] at hwrite
        exact hwrite
      · exact hfirst.symm
      · exact hx'.trans hprev.symm
    · sep_step
      · have hmore := count_more key ⟨i,hhi⟩ (hcond_1.trans_eq hx')
        sep_run
        · exact hmore.ge.trans_lt (hn.trans_lt (by assumption))
        · rw [hj', hn_1]
          rw [hmore] at hwrite
          exact hwrite
        · exact hx'.trans hprev.symm
      · have hsame := count_same key ⟨i,hhi⟩ hcond (hx'.symm.trans_le hcond_1)
        sep_run
        · rw [hj']
          rw [hsame] at hwrite
          exact hwrite
        · exact hx'.trans hprev.symm
  · sep_run

end GraphicMI.Ram.Compact
