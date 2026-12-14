module

public import GraphicMI.Ram.FreshVerifySplit
public import GraphicMI.Ram.NodeLayout

/-! Interface for integer packing. Receipts refer to original edge labels,
including when the input contains loops. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep Fresh.Driver

structure Addr where
  s : ℕ
  t : ℕ
  sg : ℕ
  sz : ℕ
  base : ℕ

variable {m n : ℕ} (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (x : Addr)

def Addr.args (x : Addr) (m N b A k : ℕ) := [m,x.s,x.t,x.sg,x.sz,x.base,N,b,A,k]

def input := Assn.list x.s (srcCells G) * Assn.list x.t (dstCells G) *
  Assn.list x.sg (Perturb.signs (-a)) * Assn.list x.sz (Perturb.mags (-a))

def before (w : ℕ) := input G a x * tail w x.base

noncomputable def after (w k : ℕ) (Z : Option (G.Packed k)) (last : ℕ) :=
  input G a x * (x.base ↦ Child.status Z) *
    Machine.packReceipt Fin.val (x.base+1) Z * tail w last

end GraphicMI.Ram.PackTrial
