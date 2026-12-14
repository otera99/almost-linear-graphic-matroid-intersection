module

public import GraphicMI.Ram.CentroidFind

/-! One pass for each side of each input. Return both its dense gate
ID and its exchange class for a routing starting on that side. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.EntryScan

open WordRAM WordRAM.Sep WordRAM.Std

wram_def entries (one : ℕ) (L,n,m,branch,gate,src,dst,out,tag) {
  for i in 0 .. m {
    x := mem[src+i]
    y := mem[dst+i]
    k := one(L,n,branch,x,y)
    mem[out+i] := mem[gate+(x+n*k)]
    if mem[branch+(x+n*k)] < mem[branch+(y+n*k)] {
      mem[tag+i] := k+k
    } else {
      mem[tag+i] := k+k+1
    }
  }
  return 0
}

variable {n m L : ℕ} (s g : Fin (L*n) → ℕ) (x y : Fin m → Fin n) (k : Fin m → Fin L)

def starts := List.ofFn fun i => g (cell (x i) (k i))

def tags := List.ofFn fun i =>
  2*(k i).val + if s (cell (x i) (k i)) < s (cell (y i) (k i)) then 0 else 1

def names := List.ofFn fun i => (x i).val

@[simp] theorem starts_length : (starts g x k).length = m := List.length_ofFn
@[simp] theorem tags_length : (tags s x y k).length = m := List.length_ofFn
@[simp] theorem names_length : (names x).length = m := List.length_ofFn

def entrySpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs,ys) args =>
    ⨆ (b : ℕ) (a : ℕ) (src : ℕ) (dst : ℕ) (out : ℕ) (tag : ℕ),
    ⌜args = [L,n,m,b,a,src,dst,out,tag] ∧ xs.length = m ∧ ys.length = m⌝ *
    Assn.list b (List.ofFn s) * Assn.list a (List.ofFn g) *
    Assn.list src (names x) * Assn.list dst (names y) * Assn.list out xs * Assn.list tag ys
  post := fun _ args r =>
    ⨆ (b : ℕ) (a : ℕ) (src : ℕ) (dst : ℕ) (out : ℕ) (tag : ℕ),
    ⌜args = [L,n,m,b,a,src,dst,out,tag] ∧ r = 0⌝ *
    Assn.list b (List.ofFn s) * Assn.list a (List.ofFn g) *
    Assn.list src (names x) * Assn.list dst (names y) *
    Assn.list out (starts g x k) * Assn.list tag (tags s x y k)

set_option maxHeartbeats 1500000 in
theorem entries_meets {p : Program} {w f one : ℕ} (hw : 1 < 2^w) (hl : 2*L < 2^w)
    (hk : ∀ i, First s (x i) (y i) (k i)) (hcode : p.procs[f]? = some (entries one))
    (hp : p.procs[one]? = some find) :
    Meets w p f ((entrySpec s g x y k).withCost fun _ _ => (54*L+170)*m+20) := by
  have hfind := find_meets s hw hp
  have hs : (List.ofFn s).length = L*n := List.length_ofFn
  have hg : (List.ofFn g).length = L*n := List.length_ofFn
  have hsrc := names_length x
  have hdst := names_length y
  have hst := starts_length g x k
  have htg := tags_length s x y k
  sep_enter ⟨xs,ys⟩
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[L,n,m,b,a,src,dst,out,tag,i,t.1,t.2.1,t.2.2],i ≤ m,(54*L+150)*(m-i)+6,
    [Assn.list b (List.ofFn s), Assn.list a (List.ofFn g),
     Assn.list src (names x),Assn.list dst (names y),
     Assn.list out ((starts g x k).take i ++ xs.drop i),
     Assn.list tag ((tags s x y k).take i ++ ys.drop i)]⟩) with ⟨r,t,u⟩
  · let j : Fin m := ⟨i,hhi⟩
    have hx : (x j).val + n*(k j).val < L*n :=
      by simpa only [cell_val] using (cell (x j) (k j)).isLt
    have hy : (y j).val + n*(k j).val < L*n :=
      by simpa only [cell_val] using (cell (y j) (k j)).isLt
    have hx' : (names x)[i] = (x j).val := by simp [names,j]
    have hy' : (names y)[i] = (y j).val := by simp [names,j]
    have h₀ := hk j
    iterate 2 sep_step
    sep_step from (x j,y j,k j)
    rw [hx'] at hx_1
    rw [hy'] at hy_1
    subst x_1 y_1 k_1
    sep_step
    sep_step
    · have hlt : s (cell (x j) (k j)) < s (cell (y j) (k j)) := by
        simp only [List.getElem_ofFn] at hcond
        exact hcond
      sep_run
      · exact set_take_append_drop (by omega) (by omega) (by simp only [starts,List.getElem_ofFn]; rfl)
      · exact set_take_append_drop (by omega) (by omega) (by
          simp [tags,← show j = ⟨i,hhi⟩ from rfl,hlt,two_mul])
    · have hlt : ¬ s (cell (x j) (k j)) < s (cell (y j) (k j)) := by
        simp only [List.getElem_ofFn] at hcond
        exact not_lt_of_ge hcond
      sep_run
      · exact set_take_append_drop (by omega) (by omega) (by simp only [starts,List.getElem_ofFn]; rfl)
      · exact set_take_append_drop (by omega) (by omega) (by
          simp [tags,← show j = ⟨i,hhi⟩ from rfl,hlt,two_mul])
  · sep_run
    · exact take_append_drop_eq hst.le h.le
    · exact take_append_drop_eq htg.le h_1.le

end GraphicMI.Ram.CentroidRoots.EntryScan
