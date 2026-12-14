/-
Adapts the union-by-size argument of WordRAM/Std/UnionFind.lean from
https://github.com/mahdi-jfri/WordRam at revision
d9587a3f2aaec7e28160e92cfd52fce0f5764766.
Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.DifferenceFind

/-! Merge the two components of a tight directed arc. -/

@[expose] public section

namespace GraphicMI.Ram.Difference
open WordRAM WordRAM.Sep WordRAM.Std

wram_def merge (findP : ℕ) (a,b,n,lim,x,y,edge) {
  rx := findP(a,b,lim,x,0)
  ry := findP(a,b,lim,y,0)
  if rx == ry { return rx }
  dx := findP(a,b,lim,x,1)
  dy := findP(a,b,lim,y,1)
  delta := edge+dx-dy
  sx := mem[a+n+rx]
  sy := mem[a+n+ry]
  if sx < sy {
    mem[a+rx] := ry
    mem[a+n+ry] := sx+sy
    mem[b+rx] := 2*lim - delta
    return ry
  } else {
    mem[a+ry] := rx
    mem[a+n+rx] := sx+sy
    mem[b+ry] := delta
    return rx
  }
}

variable (L : Labels) (n : ℕ)

def mergeSpec : Spec (ℕ → ℕ) where
  pre S args := ⨆ (a : ℕ) (b : ℕ) (x : ℕ) (y : ℕ),
    ⌜args = [a,b,n,L.U,x,y,L.diff y x] ∧ x < n ∧ y < n⌝ * forest L n a b S
  post S args v := ⨆ (a : ℕ) (b : ℕ) (x : ℕ) (y : ℕ) (S' : ℕ → ℕ),
    ⌜args = [a,b,n,L.U,x,y,L.diff y x] ∧ IsUnion n S x y v S'⌝ * forest L n a b S'

def mergeCost (n : ℕ) := 4*findCost n + 150

set_option maxHeartbeats 1800000 in
theorem merge_meets {w : ℕ} {p : Program} {f findP : ℕ}
    (hw : 2 < 2^w) (hU : 4*L.U < 2^w) (hp : p.procs[f]? = some (merge findP))
    (hf : p.procs[findP]? = some find) :
    Meets w p f ((mergeSpec L n).withCost fun _ _ => mergeCost n) := by
  have hfind := find_meets L n (w := w) (by omega) hU hf
  sep_enter S
  iterate 2 sep_step
  simp only [ite_true] at hrx hry
  subst rx ry
  sep_step
  · sep_run
    unfold mergeCost
    omega
  · sep_step
    iterate 2 sep_step
    simp only [Nat.one_ne_zero,ite_false] at hdx hdy
    subst dx dy
    have hbound := L.small y x
    have hbound' := L.small x (S x)
    have he := L.join x y (S x) (S y)
    have he' := L.reverse (S y) (S x)
    sep_step
    sep_apply forest_eq L n a b S
    have hI : Inv L n t q S d := by assumption
    have ht := hI.tree.length
    have hq := hI.length
    have hrx := hI.tree.rep_lt x h
    have hry := hI.tree.rep_lt y h_1
    have hSx := hI.tree.rep_rep x h
    have hSy := hI.tree.rep_rep y h_1
    have hcx : t[n + S x] = classSize n S (S x) := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]
      exact (hI.tree.root _ hrx hSx).2.2
    have hcy : t[n + S y] = classSize n S (S y) := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]
      exact (hI.tree.root _ hry hSy).2.2
    iterate 2 sep_step
    obtain rfl : sx = classSize n S (S x) := hsx.trans hcx
    obtain rfl : sy = classSize n S (S y) := hsy.trans hcy
    have hsum := classSize_add_le n S hcond
    sep_step
    · iterate 3 sep_step
      have hh := hI.link hry hrx hSy hSx (Ne.symm hcond) hcond_1.le
      rw [Nat.add_comm (classSize n S (S y)),← he',← he] at hh
      sep_apply forest_intro (a := a) (b := b) hh
      sep_run
      all_goals first | (unfold mergeCost; omega) | exact isUnion_link (.inr ⟨rfl,rfl⟩)
    · iterate 3 sep_step
      have hh := hI.link hrx hry hSx hSy hcond hcond_1
      rw [← he] at hh
      sep_apply forest_intro (a := a) (b := b) hh
      sep_run
      all_goals first | (unfold mergeCost; omega) | exact isUnion_link (.inl ⟨rfl,rfl⟩)

end GraphicMI.Ram.Difference
