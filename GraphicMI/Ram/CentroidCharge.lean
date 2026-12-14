module

public import GraphicMI.Ram.CentroidNumbering

/-!
# Total scans including dense numbering and pointer extraction

This is an indexed-operation count. The earlier Word RAM timing results
cover the compaction and initial spanning forest separately.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {S : ℕ → ℕ} {f : Vector ℕ m}

/-- Additional scans after the sparse matrix and input table. Terms for
each domain include list construction, filtering, initializing the rank
array, and column lookups. Each retained item also generates a rank
write, an inverse entry and a bounded number of pointer probes. -/
def numberingScans (f : Vector ℕ m) (z : Matrix n m N) :=
  8 * m + 4 * (treeLabels f).length + 8 * cells n N + 12 * (gateList z).length

theorem numberingScans_le (f : Vector ℕ m) (z : Matrix n m N) (hn : n ≤ 2*m) :
    numberingScans f z ≤ 52 * (1 + Nat.clog 2 (2*N)) * m := by
  have hm : m ≤ (1 + Nat.clog 2 (2*N)) * m := Nat.le_mul_of_pos_left _ (by omega)
  have hc : cells n N ≤ 2 * ((1 + Nat.clog 2 (2*N)) * m) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hn
  have hg := gateList_le z
  have ht := treeLabels_length f
  rw [Nat.mul_assoc]
  unfold numberingScans
  omega

def totalScans (G : LGraph (Fin n) (Fin m)) (z : Vector ℕ n) (f : Vector ℕ m) (N : ℕ) :=
  scans G z f N + numberingScans f (assemble G z f N)

theorem Valid.totalScans_le (h : Valid G S) (P : TreeCuts G T) (hf : Lists f T)
    (hn : n ≤ 2*m) (N : ℕ) :
    totalScans G (table n S) f N ≤ 152 * (1 + Nat.clog 2 (2*N)) * (m+1) := by
  have hs := h.scans_le P hf hn N
  have hd := numberingScans_le f (CentroidRoots.assemble G (table n S) f N) hn
  unfold totalScans
  rw [show 152 = 100 + 52 by rfl,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add hs (hd.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

end GraphicMI.Ram.CentroidRoots
