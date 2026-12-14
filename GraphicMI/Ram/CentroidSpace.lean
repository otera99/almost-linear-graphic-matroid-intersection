module

public import GraphicMI.Ram.WiringLayout
public import GraphicMI.Ram.CentroidPrepare
public import WordRAM.Std.Array

/-! A single scratch interval for the hierarchy including construction
of both orientations and a private copy of the representative column. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.HierarchyRAM

open WordRAM WordRAM.Sep WordRAM.Std EntryScan

def space (n m c : ℕ) := n+(n+(2*m+(2*m+(2*m+(2*m+(n+(c+11*c)))))))

theorem space_eq (n m c : ℕ) : space n m c = 3*n+8*m+12*c := by unfold space; omega

private theorem leading {g c : ℕ} (x : ℕ) (h : g ≤ c) :
    Assn.free x c = Assn.list x (List.replicate g 0) * Assn.free (x+g) (c-g) := by
  rw [← Assn.free_add,Nat.add_sub_of_le h]

theorem split (x n m c k : ℕ) (hk : k ≤ 2*m) :
    let y := x+n+n
    let z := y+2*m+2*m+2*m+2*m
    Assn.free x (space n m c) =
      Assn.list x (List.replicate n 0) * Assn.list (x+n) (List.replicate n 0) *
      Assn.list y (List.replicate k 0) * Assn.free (y+k) (2*m-k) *
      Assn.list (y+2*m) (List.replicate k 0) * Assn.free (y+2*m+k) (2*m-k) *
      Assn.list (y+2*m+2*m) (List.replicate k 0) * Assn.free (y+2*m+2*m+k) (2*m-k) *
      Assn.list (y+2*m+2*m+2*m) (List.replicate k 0) * Assn.free (y+2*m+2*m+2*m+k) (2*m-k) *
      Assn.list z (List.replicate n 0) * Assn.list (z+n) (List.replicate c 0) *
      Assn.list (z+n+c) (List.replicate (11*c) 0) := by
  dsimp only [space]
  iterate 8 rw [Assn.free_add']
  rw [leading (x+n+n) hk,leading (x+n+n+2*m) hk,leading (x+n+n+2*m+2*m) hk,
    leading (x+n+n+2*m+2*m+2*m) hk]
  simp only [mul_assoc,Assn.free]

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (X : Source G N) (ht : G.SpanningForest T)

theorem root_eq : names (root (table n X.roots)) = column n X.roots := by
  simp [names,X.valid.lookup,column]

theorem root_len : (column n X.roots).length = n := by rw [← root_eq X]; exact names_length _

noncomputable def spec (w : ℕ) : Spec Unit where
  pre _ args :=
    let c := cells n N
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (roots : ℕ) (e : ℕ) (pa : ℕ) (br : ℕ) (tmp : ℕ),
    ⌜args = [levels N,n,m,src,dst,flag,roots,e,pa,br,tmp] ∧ tmp+space n m c < 2^w⌝ *
    Wire.source (X.stage ht) src dst flag * Assn.list roots (column n X.roots) *
    Assn.free e c * Assn.free pa c * Assn.free br c * Assn.free tmp (space n m c)
  post _ args ret :=
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (roots : ℕ) (e : ℕ) (pa : ℕ) (br : ℕ) (tmp : ℕ),
    ⌜args = [levels N,n,m,src,dst,flag,roots,e,pa,br,tmp] ∧ ret = 0⌝ *
    Wire.source (X.stage ht) src dst flag * Assn.list roots (column n X.roots) *
    Wire.sparse (X.stage ht) e pa br

end GraphicMI.Ram.CentroidRoots.HierarchyRAM
