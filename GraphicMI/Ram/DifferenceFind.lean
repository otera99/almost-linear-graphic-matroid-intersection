/-
Adapts the undirected Union-Find algorithms and proofs in
WordRAM/Std/UnionFind.lean from https://github.com/mahdi-jfri/WordRam
at revision d9587a3f2aaec7e28160e92cfd52fce0f5764766.
Apache-2.0, see LICENSE-WordRam.
-/
module

public import GraphicMI.Ram.Difference

/-! Return a representative or the signed offset to that representative. -/

@[expose] public section

namespace GraphicMI.Ram.Difference
open WordRAM WordRAM.Sep WordRAM.Std

variable (L : Labels) (n : ℕ) {w : ℕ} {p : Program} {f : ℕ}

wram_def start (initP : ℕ) (a,b,n) {
  v := initP(a,n)
  return 0
}

def startSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (b : ℕ), ⌜args = [a,b,n]⌝ *
    Assn.list a (List.replicate (2*n) 0) * Assn.list b (List.replicate n 0)
  post _ args v := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a,b,n] ∧ v = 0⌝ * forest L n a b id

theorem start_meets {initP : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some (start initP)) (hi : p.procs[initP]? = some ufInit) :
    Meets w p f ((startSpec L n).withCost fun _ _ => 25*n+40) := by
  have hinit := ufInit_meets hw hi
  sep_enter
  sep_step
  sep_apply Assn.uf_eq a n id
  have hin : Inv L n t (List.replicate n 0) id d :=
    ⟨by assumption,List.length_replicate,by simp⟩
  sep_apply forest_intro (a := a) (b := b) hin
  sep_run

wram_def find (a,b,lim,x,mode) {
  v := lim
  while (mem[a+x] == x) == 0 {
    v := v + mem[b+x] - lim
    x := mem[a+x]
  }
  if mode == 0 { return x } else { return v }
}

def findSpec : Spec (ℕ → ℕ) where
  pre S args := ⨆ (a : ℕ) (b : ℕ) (x : ℕ) (mode : ℕ),
    ⌜args = [a,b,L.U,x,mode] ∧ x < n⌝ * forest L n a b S
  post S args v := ⨆ (a : ℕ) (b : ℕ) (x : ℕ) (mode : ℕ),
    ⌜args = [a,b,L.U,x,mode] ∧ v = if mode = 0 then S x else L.diff x (S x)⌝ *
    forest L n a b S

def findCost (n : ℕ) := 35 * Nat.log 2 n + 35

set_option maxHeartbeats 950000 in
theorem find_meets (hw : 1 < 2^w) (hU : 4*L.U < 2^w)
    (hp : p.procs[f]? = some find) :
    Meets w p f ((findSpec L n).withCost fun _ _ => findCost n) := by
  sep_enter S
  sep_apply forest_eq L n a b S
  have hI := h_1
  have ht := hI.tree.length
  have hq := hI.length
  sep_step
  sep_while (fun c =>
    (⟨[a,b,L.U,c,mode,L.diff x c], c < n ∧ S c = S x, 35*d c+21,
      [Assn.list a t,Assn.list b q]⟩ : SInv)) (fun c => d c) from x with c
  · have hne : t[c] ≠ c := by simpa using hcond
    have hS : S c ≠ c := fun hr => hne (by
      have := (hI.tree.root c hinv hr).1
      rwa [List.getD_eq_getElem _ _ (by omega)] at this)
    obtain ⟨_,hl,hs,hd⟩ := hI.tree.step c hinv hS
    have he := hI.edge c hinv hS
    rw [List.getD_eq_getElem _ _ (by omega)] at hl hs hd he
    rw [List.getD_eq_getElem _ _ (by omega)] at he
    have hbound := L.small x c
    have hbound' := L.small c t[c]
    have hstep := L.step x c t[c]
    sep_run
  · have hroot : S c = c := by
      by_contra hS
      have := (hI.tree.step c hinv hS).1
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      simp [this] at hcond
    have hv := hroot.symm.trans hinv_1
    sep_apply forest_intro (a := a) (b := b) hI
    sep_run
  · have := hI.tree.depth_le_log h
    simp only [findCost]
    push_cast
    wr_omega

end GraphicMI.Ram.Difference
