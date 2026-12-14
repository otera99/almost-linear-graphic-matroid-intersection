module

public import GraphicMI.Ram.CentroidBootRuns
public import GraphicMI.Ram.CentroidAdapter

/-!
# Relocatable vertex compaction, forest and component tables

The return value is the number of vertices. The work array starts with
the rank, the initial forest mask, and one representative per vertex.
The rank is also the acceptance check at a unit-budget leaf.
-/

@[expose] public section
namespace GraphicMI.Ram.Child
open WordRAM WordRAM.Sep WordRAM.Std CentroidRoots

wram_def boot (tagP sortP scatterP scanP dumpP : ℕ) (m,x,work) {
  l := m+m
  mask := work+1
  a := mask+m*7
  z := tagP(x,l,a)
  z := sortP(a,a+l*2,l,2,0)
  n := scatterP(a,l,x)
  k := scanP(mask+m+n,n,m,x,x+m,mask)
  z := dumpP(mask+m+n,n,mask+m)
  mem[work] := k
  return n
}

def bootBlock (u : ℕ) : List Stmt :=
  [boot (u+1) (u+2) (u+3) (u+7) (u+11), Compact.tag,msortRec (u+4) (u+5) (u+2),
    Compact.scatter,mergeRec (u+6),copy,copySlice,scan (u+8) (u+9) (u+10),ufInit,ufFind,
    ufUnion (u+9),dump (u+9)]

variable {m n w u : ℕ} {p : Program} (key : Fin (m+m) → ℕ) (K : LGraph (Fin n) (Fin m))

def rootsAt (z : ℕ) : Assn :=
  ⨆ S : ℕ → ℕ, ⌜Valid K S⌝ * Assn.list z (column n S)

theorem root_output {z : ℕ} {S : ℕ → ℕ} (h : Valid K S) :
    Assn.list z (column n S) ≤ rootsAt K z * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of S le_rfl)
  rw [Assn.pure_of_holds h,one_mul]

noncomputable def initialized (x work : ℕ) :=
  Assn.list x (srcCells K) * Assn.list (x+m) (dstCells K) *
    (work ↦ (selected K m).card) * Assn.list (work+1) (flags K) *
    rootsAt K (work+1+m)

noncomputable def bootSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (x : ℕ) (work : ℕ),
    ⌜args = [m,x,work] ∧ x+m+m < 2^w ∧ work+1+Boot.scratch m < 2^w⌝ *
    Assn.list x (List.ofFn key) * Assn.free work (Boot.scratch m+1)
  post _ args ret := ⨆ (x : ℕ) (work : ℕ),
    ⌜args = [m,x,work] ∧ ret = n⌝ * initialized K x work

theorem split_scratch (work m : ℕ) :
    Assn.free work (Boot.scratch m+1) =
    (work ↦ 0) * Assn.list (work+1) (List.replicate (m*7) 0) *
      Assn.list (work+1+m*7) (List.replicate ((m+m)*2) 0) *
      Assn.list (work+1+m*7+(m+m)*2) (List.replicate ((m+m)*2) 0) := by
  rw [Assn.free_succ,Boot.scratch,Assn.free_add,Assn.free_add]
  simp only [Assn.free,mul_assoc]

theorem split_endpoints (x : ℕ) (he : Compact.compacted key = srcCells K ++ dstCells K) :
    Assn.list x (Compact.compacted key) =
    Assn.list x (srcCells K) * Assn.list (x+m) (dstCells K) := by
  rw [he,Assn.list_append,src_length]

set_option maxHeartbeats 2200000 in
theorem boot_meets (hp : p.HasAt u (bootBlock u)) (hw : 7 < 2^w)
    (hn : (Compact.names key).card = n)
    (he : Compact.compacted key = srcCells K ++ dstCells K) :
    Meets w p u ((bootSpec key K w).withCost fun _ _ => Boot.cost n m + 30) := by
  have h0 : p.procs[u]? = some (boot (u+1) (u+2) (u+3) (u+7) (u+11)) :=
    hp 0 (by simp [bootBlock])
  have htag := Compact.tag_meets key (p := p) (f := u+1) (w := w)
    (by omega) (hp 1 (by simp [bootBlock]))
  have hsort := sort_meets (p := p) (f := u+2) (mg := u+4) (cp := u+5) (cs := u+6)
    (w := w) (hp 2 (by simp [bootBlock])) (hp 4 (by simp [bootBlock]))
    (hp 5 (by simp [bootBlock])) (hp 6 (by simp [bootBlock]))
  have hsct := Compact.scatter_meets key (p := p) (f := u+3) (w := w)
    (by omega) (hp 3 (by simp [bootBlock]))
  have hscan := scan_meets K (p := p) (f := u+7) (initP := u+8) (findP := u+9) (unionP := u+10)
    (w := w) (by omega) (hp 7 (by simp [bootBlock])) (hp 8 (by simp [bootBlock]))
    (hp 9 (by simp [bootBlock])) (hp 10 (by simp [bootBlock]))
  have hdump := dump_meets (p := p) (f := u+11) (findP := u+9) (w := w) (by omega)
    (hp 11 (by simp [bootBlock])) (hp 9 (by simp [bootBlock]))
  have hU := Compact.pairs_uniform key
  have hL := Compact.pairs_length key
  have hc : n ≤ m+m := hn ▸ Compact.card_le key
  sep_enter ghost with hx hs
  unfold Boot.scratch at hs
  sep_apply split_scratch work m
  iterate 3 sep_step
  sep_step
  sep_step from (Compact.pairs key, _, 2, 0)
  sep_step from ()
  subst n_1
  sep_apply split_endpoints key K x he
  sep_apply Boot.forest_space (work+1) hc
  sep_step
  subst k
  sep_apply state_eq K m (work+1+m+n)
  sep_apply Assn.uf_eq (work+1+m+n) n S
  have hu : UFInv n t S d := by assumption
  have hv : Valid K S := ⟨by assumption,hu.rep_lt,hu.rep_rep⟩
  sep_apply Assn.uf_intro hu
  sep_step from (n,S,_)
  sep_step
  sep_apply root_output K (z := work+1+m) hv
  sep_apply (initialized.eq_def K x work).symm
  sep_run
  unfold Boot.cost CentroidRoots.cost Compact.cost
  rw [hL]
  omega

end GraphicMI.Ram.Child
