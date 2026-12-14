module

public import GraphicMI.Ram.CentroidCode

/-!
# Compact hierarchy RAM from a reusable root column to all sparse rows

The same program and scratch layout apply after every forest update.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.HierarchyRAM

open LGraph TreeCuts Search EntryScan Dfs WordRAM WordRAM.Sep WordRAM.Std

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (X : Source G N) (ht : G.SpanningForest T)

def cost (n m N : ℕ) := 17*n+290*m+(3014*m+590)*levels N+380

theorem cost_le (h : n ≤ 2*m) : cost n m N ≤ 3800*levels N*(m+1) := by
  have hl : 1 ≤ levels N := Nat.le_add_right _ _
  unfold cost
  nlinarith

theorem matrix_eq {f : Vector ℕ m} (hf : CentroidRoots.Lists f T) :
    Sweep.matrix (chooseOrder G hf) (Indexed.get some [] (Indexed.labelled some G (treeLabels f)))
      (table n X.roots) N = (X.prepare ht hf).matrix := by
  change _ = assemble G (table n X.roots) f N
  rw [assemble]
  simp only [neighbors]
  rfl

include X in
theorem cost_stage :
    Sweep.allCost (chooseOrder G (lists_bits T)) N ≤ (3014*m+590)*levels N+25 := by
  have hh := Sweep.one_compact (G := G) (lists_bits T) X.compact
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 4300 in
theorem meets {M : Program} {w f : ℕ} (hp : M.HasAt f (code f))
    (hw : 11 < 2^w) (hn : 4*n*n+n < 2^w)
    (hm : 2*m < 2^w) (hc : 11*cells n N < 2^w) :
    Meets w M f ((spec X ht w).withCost fun _ _ => cost n m N) := by
  let L := X.stage ht
  let a := Sparse.maskBit (bits T)
  let k := 2*Prefix.count a m
  let K := chooseOrder G (lists_bits T)
  let inc := Indexed.get some [] (Indexed.labelled some G (treeLabels (bits T)))
  let D := Dfs.Lists.data (Dfs.Lists.both G (Prefix.kept a m))
  let P := G.treeCuts ht
  have hl : Indexed.Labelled G T inc := labelled_ok (lists_bits T) G
  have hd : Represents D K.adj inc := Dfs.Lists.represents G P (lists_bits T) hl
  have hb : budget K.adj Finset.univ < 2^w :=
    ((build_budget G (treeLabels (bits T))).trans_le
      (Nat.mul_le_mul_left 2 (treeLabels_length _))).trans_lt hm
  have hpass := linked D K inc P X.valid (fun _ _ => rfl) hd hl hw hn hc hb hp
  have hcopy := copy_meets (w := w) (p := M) (f := f+1) (hp 1 (by simp))
  have hprep := Dfs.Lists.prepare_meets G a (w := w) (P := M) (f := f+2)
    (expandP := f+4) (linksP := f+5) (by omega) hm (hp 2 (by simp)) (hp 4 (by simp))
    (hp 5 (by simp))
  have hmain : M.procs[f]? = some (build (f+1) (f+2) (f+3)) := hp 0 (by simp)
  have hdeg : Dfs.Lists.degrees (Dfs.Lists.both G (Prefix.kept a m)) =
      Schedule.degree K.adj := Dfs.Lists.degrees_eq G (lists_bits T)
  have hmat : Sweep.matrix K inc (table n X.roots) N = L.matrix := matrix_eq X ht (lists_bits T)
  have hk : k ≤ 2*m := Nat.mul_le_mul_left 2 (Prefix.count_le _ _)
  have hc' : cells n N = n*levels N := Nat.mul_comm _ _
  have ht' := cost_stage (T := T) X
  have hlen := root_len X
  have hsum : 11*cells n N = 11*n*levels N := by rw [hc',Nat.mul_assoc]
  have hcost : cost n m N = 17*n+290*m+(3014*m+590)*levels N+380 := rfl
  sep_enter z with hfit
  rw [space_eq] at hfit
  sep_apply Wire.source.eq_def L src dst flag
  sep_apply split tmp n m (cells n N) k hk
  iterate 8 sep_step
  subst_vars
  sep_step from (column n X.roots,List.replicate n 0)
  sep_step from ()
  sep_apply congrArg (Assn.list (tmp+n)) (congrArg List.ofFn hdeg)
  have hkeys (g : ℕ) :
      Assn.list g (column n X.roots) * Assn.list (g+n) (List.replicate (cells n N) 0) =
        Assn.list g (names (root (table n X.roots)) ++ List.replicate (n*levels N) 0) := by
    rw [Assn.list_append,root_eq X,hlen,hc']
  sep_apply hkeys (tmp+n+n+2*m+2*m+2*m+2*m)
  sep_apply congrArg (Assn.list (tmp+n+n+2*m+2*m+2*m+2*m+n+cells n N))
    (congrArg (fun u => List.replicate u 0) hsum)
  have hzeros (x : ℕ) : Assn.free x (cells n N) = Assn.list x (List.replicate (n*levels N) 0) :=
    by rw [hc']; rfl
  sep_apply hzeros e
  sep_apply hzeros pa
  sep_apply hzeros br
  sep_step from ()
  sep_apply (Wire.source.eq_def L src dst flag).symm
  have hs := Wire.sparse.eq_def L e pa br
  rw [← hmat] at hs
  sep_apply hs.symm
  sep_run
  rw [hcost,hlen]
  unfold K
  omega

end GraphicMI.Ram.CentroidRoots.HierarchyRAM
