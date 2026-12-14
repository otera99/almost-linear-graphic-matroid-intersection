module

public import GraphicMI.Ram.CentroidGates

/-! Reading two endpoint columns in the sparse branch table determines
the first separating level. Every level contributes one comparison. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.EntryScan

open WordRAM WordRAM.Sep WordRAM.Std

wram_def find (L,n,branch,x,y) {
  k := L
  for i in 0 .. L {
    if mem[branch+(x+n*i)] == mem[branch+(y+n*i)] { skip } else {
      if k == L { k := i }
    }
  }
  return k
}

variable {L n : ℕ} (s : Fin (L*n) → ℕ)

def cell (x : Fin n) (i : Fin L) : Fin (L*n) := finProdFinEquiv (i,x)

theorem cell_val (x : Fin n) (i : Fin L) :
    (cell x i).val = x.val + n*i.val := finProdFinEquiv_apply_val _

structure First (x y : Fin n) (k : Fin L) : Prop where
  before : ∀ i : Fin L, i.val < k.val → s (cell x i) = s (cell y i)
  hit : s (cell x k) ≠ s (cell y k)

def seen (k : Fin L) (j : ℕ) := if k.val < j then k.val else L

@[simp] theorem seen_zero (k : Fin L) : seen k 0 = L := by simp [seen]
@[simp] theorem seen_full (k : Fin L) : seen k L = k.val := by simp [seen]

def spec : Spec (Fin n × Fin n × Fin L) where
  pre := fun (x,y,k) args => ⨆ b : ℕ,
    ⌜args = [L,n,b,x.val,y.val] ∧ First s x y k⌝ * Assn.list b (List.ofFn s)
  post := fun (_,_,k) args r => ⨆ (b : ℕ) (x : ℕ) (y : ℕ),
    ⌜args = [L,n,b,x,y] ∧ r = k.val⌝ * Assn.list b (List.ofFn s)

set_option maxHeartbeats 1000000 in
theorem find_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some find) : Meets w p f ((spec s).withCost fun _ _ => 54*L+20) := by
  have hl : (List.ofFn s).length = L*n := List.length_ofFn
  sep_enter ⟨x,y,k⟩
  sep_step
  sep_for fun i => ⟨[L,n,b,x.val,y.val,seen k i,i],i ≤ L,45*(L-i)+6,
    [Assn.list b (List.ofFn s)]⟩
  · let j : Fin L := ⟨i,hhi⟩
    have hx : x.val+n*i < L*n := by simpa only [cell_val] using (cell x j).isLt
    have hy : y.val+n*i < L*n := by simpa only [cell_val] using (cell y j).isLt
    sep_step
    · have he : s (cell x j) = s (cell y j) := by
        simp only [List.getElem_ofFn] at hcond
        exact hcond
      have hne : i ≠ k.val := fun eq => h.hit ((show j = k from Fin.ext eq) ▸ he)
      unfold seen
      split <;> split <;> sep_run
    · have hd : s (cell x j) ≠ s (cell y j) := by
        simp only [List.getElem_ofFn] at hcond
        exact hcond
      have hle : k.val ≤ i := Nat.le_of_not_lt (fun hlt => hd (h.before j hlt))
      rw [show seen k (i+1) = k.val from ite_eq_left (by omega)]
      by_cases he : k.val < i
      · rw [seen,ite_eq_left he]
        sep_run
      · rw [seen,ite_eq_right he]
        sep_run
  · sep_run

end GraphicMI.Ram.CentroidRoots.EntryScan
