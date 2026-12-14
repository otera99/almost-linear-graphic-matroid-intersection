module

public import GraphicMI.Ram.CentroidSpace
public import GraphicMI.Ram.AllocPair

/-! Reserve two sparse matrix outputs and private workspaces before the
network construction. Both original representative columns survive. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction Project

def cut (n m N base : ℕ) :=
  base + (3*cells n N + HierarchyRAM.space n m (cells n N))

def next (n r m N base : ℕ) :=
  base + (3*cells n N + HierarchyRAM.space n m (cells n N)) +
    (3*cells r N + HierarchyRAM.space r m (cells r N))

theorem cut_eq (n m N base : ℕ) : cut n m N base =
    base+(3*cells n N+(3*n+8*m+12*cells n N)) := by rw [cut,HierarchyRAM.space_eq]

theorem next_eq (n r m N base : ℕ) : next n r m N base =
    base+(3*cells n N+(3*n+8*m+12*cells n N))+
      (3*cells r N+(3*r+8*m+12*cells r N)) := by
  rw [next,HierarchyRAM.space_eq,HierarchyRAM.space_eq]

theorem layout (n r m N base : ℕ) : next n r m N base =
    base + (3*n+3*r+16*m+15*cells n N+15*cells r N) := by
  rw [next_eq]
  omega

private theorem reserve {n m N base w : ℕ} (h : cut n m N base ≤ 2^w) :
    let c := cells n N
    Assn.free base (2^w-base) =
      Assn.free base c * Assn.free (base+c) c * Assn.free (base+c+c) c *
      Assn.free (base+c+c+c) (HierarchyRAM.space n m c) *
      Assn.free (cut n m N base) (2^w-cut n m N base) := by
  let c := cells n N
  let d := HierarchyRAM.space n m c
  have he : 2^w-base = c+(c+(c+(d+(2^w-cut n m N base)))) := by
    dsimp only [d,c,cut] at *
    omega
  have ha : base+c+c+c+d = cut n m N base := by unfold cut d c; omega
  rw [he]
  iterate 4 rw [Assn.free_add']
  rw [ha]
  simp only [mul_assoc]
  rfl

theorem space {n r m N base w : ℕ} (h : next n r m N base < 2^w) :
    let c := cells n N
    let d := cells r N
    let q := cut n m N base
    Assn.free base (2^w-base) =
      Assn.free base c * Assn.free (base+c) c * Assn.free (base+c+c) c *
      Assn.free (base+c+c+c) (HierarchyRAM.space n m c) *
      Assn.free q d * Assn.free (q+d) d * Assn.free (q+d+d) d *
      Assn.free (q+d+d+d) (HierarchyRAM.space r m d) *
      Assn.free (next n r m N base) (2^w-next n r m N base) := by
  have ht : cut n m N base ≤ 2^w := (Nat.le_add_right _ _).trans h.le
  have hr : cut r m N (cut n m N base) ≤ 2^w := h.le
  rw [reserve ht,reserve hr]
  simp only [mul_assoc]
  rfl

variable {m n N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (X : Source G N) (ht : G.SpanningForest T)

theorem source (i j f : ℕ) :
    Wire.source (X.stage ht) i j f =
      Assn.list i (EntryScan.names G.src) * Assn.list j (EntryScan.names G.dst) *
      Assn.list f (CentroidRoots.bits T).toList := by
  rw [Wire.source,← Sparse.bits_mask]
  rfl

end GraphicMI.Ram.ForestRound
