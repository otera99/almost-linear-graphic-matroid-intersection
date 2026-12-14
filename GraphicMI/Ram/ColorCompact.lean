module

public import GraphicMI.Ram.ChildBoot

/-! Relocatable compaction of a pair of endpoint columns. -/

@[expose] public section
namespace GraphicMI.Ram.Renumber
open WordRAM WordRAM.Sep WordRAM.Std

wram_def run (tagP sortP scatterP : ℕ) (m,x,a) {
  l := m+m
  z := tagP(x,l,a)
  z := sortP(a,a+l*2,l,2,0)
  n := scatterP(a,l,x)
  return n
}

def code (u : ℕ) : List Stmt :=
  [run (u+1) (u+2) (u+3),Compact.tag,msortRec (u+4) (u+5) (u+2),
   Compact.scatter,mergeRec (u+6),copy,copySlice]

variable {m n w u : ℕ} {p : Program} (key : Fin (m+m) → ℕ)
    (K : LGraph (Fin n) (Fin m))

def spec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (x : ℕ) (a : ℕ),
    ⌜args = [m,x,a] ∧ x+m+m < 2^w ∧ a+8*m < 2^w⌝ *
    Assn.list x (List.ofFn key) * Assn.free a (8*m)
  post _ args ret := ⨆ (x : ℕ) (a : ℕ),
    ⌜args = [m,x,a] ∧ ret = n⌝ *
    Assn.list x (srcCells K) * Assn.list (x+m) (dstCells K)

set_option maxHeartbeats 1500000 in
theorem run_meets (hp : p.HasAt u (code u)) (hw : 2 < 2^w)
    (hn : (Compact.names key).card = n)
    (he : Compact.compacted key = srcCells K ++ dstCells K) :
    Meets w p u ((spec key K w).withCost fun _ _ => Compact.cost (m+m)) := by
  have h0 : p.procs[u]? = some (run (u+1) (u+2) (u+3)) := hp.head
  have htag := Compact.tag_meets key (p := p) (f := u+1) (w := w)
    hw (hp 1 (by simp [code]))
  have hsort := sort_meets (p := p) (f := u+2) (mg := u+4) (cp := u+5) (cs := u+6)
    (w := w) (hp 2 (by simp [code])) (hp 4 (by simp [code]))
    (hp 5 (by simp [code])) (hp 6 (by simp [code]))
  have hsct := Compact.scatter_meets key (p := p) (f := u+3) (w := w)
    hw (hp 3 (by simp [code]))
  have hU := Compact.pairs_uniform key
  have hL := Compact.pairs_length key
  sep_enter ghost with hx ha
  have hs : Assn.free a (8*m) = Assn.list a (List.replicate ((m+m)*2) 0) *
      Assn.list (a+(m+m)*2) (List.replicate ((m+m)*2) 0) := by
    rw [show 8*m = (m+m)*2+(m+m)*2 by omega,Assn.free_add']; rfl
  sep_apply hs
  iterate 2 sep_step
  sep_step from (Compact.pairs key, _, 2, 0)
  sep_step from ()
  subst n_1
  sep_apply Child.split_endpoints key K x he
  sep_run
  unfold Compact.cost
  rw [hL]; omega

end GraphicMI.Ram.Renumber
