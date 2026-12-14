module

public import GraphicMI.Ram.CentroidLinks
public import GraphicMI.Ram.DenseIndex
public import GraphicMI.Ram.Wiring

/-!
# Explicit gate and tree-edge orders from the two sparse tables

Iterate over positions in layer-major order. Each nonempty slot gives
one gate. Iterate over the tree mask in edge order for the outputs.
Neither enumeration uses a finite choice principle.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search.Indexed

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {P : TreeCuts G T} {A : P.Arrangement N} {f : Vector ℕ m}

abbrev cells (n N : ℕ) := (1 + Nat.clog 2 (2*N)) * n
abbrev Addr (n N : ℕ) := Level N × Fin n

def addr : Addr n N ≃ Fin (cells n N) := finProdFinEquiv

theorem addr_val (i : Level N) (x : Fin n) :
    (addr (i,x)).val = x.val + n * i.val := finProdFinEquiv_apply_val (i,x)

def gateList (z : Matrix n m N) :=
  ((List.finRange (cells n N)).map addr.symm).filter fun a =>
    (read some z a.1 a.2).isSome

variable {z : Matrix n m N}

theorem gateList_nodup (z : Matrix n m N) : (gateList z).Nodup :=
  ((List.nodup_finRange _).map addr.symm.injective).filter _

theorem gateList_le (z : Matrix n m N) : (gateList z).length ≤ cells n N := by
  exact (List.length_filter_le _ _).trans_eq (by simp)

theorem Matches.mem (h : Matches A z) (a : Addr n N) :
    a ∈ gateList z ↔ a.2 ≠ A.H.root a.1 a.2 := by
  have hm : a ∈ (List.finRange (cells n N)).map addr.symm :=
    List.mem_map.mpr ⟨addr a,List.mem_finRange _,addr.symm_apply_apply _⟩
  rw [gateList,List.mem_filter,and_iff_right hm]
  have he := h.gate a.1 a.2
  rw [← Option.isSome_map (f := fun _ => (a.1,a.2))]
  change (gateAt some z a.1 a.2).isSome = true ↔ _
  rw [he,Option.isSome_map,Option.isSome_iff_ne_none,Ne,Ne,A.none_iff]

def Matches.gates (h : Matches A z) : A.Gate ≃ Fin (gateList z).length :=
  DenseIndex.order addr (gateList_nodup z) h.mem

def Lists.outputs (hf : Lists f T) : ↥T ≃ Fin (treeLabels f).length :=
  DenseIndex.order (Equiv.refl _) ((List.nodup_finRange _).filter _) hf

theorem Matches.gates_le (h : Matches A z) :
    (gateList z).length ≤ (1 + Nat.clog 2 (2*N)) * T.card := by
  simpa only [Fintype.card_congr h.gates,Fintype.card_fin] using A.gate_bound

theorem Lists.outputs_eq (hf : Lists f T) : (treeLabels f).length = T.card := by
  simpa using (Fintype.card_congr hf.outputs).symm

/-- Encode a branch by zero at a root and edge ID plus one elsewhere. -/
def branchId (m : ℕ) : Option (Fin m) ↪ ℕ where
  toFun a := optIndex (a.map Fin.val)
  inj' := by
    rintro (_ | x) (_ | y) <;> simp [optIndex,Fin.ext_iff]

variable (G f z)

structure Columns (m g : ℕ) where
  entry : Fin m → Bool → Option ℕ
  exit : Fin g → ℕ
  up : Fin g → Option ℕ
  tag : Fin m → Bool → ℕ

/-- The ranks and the inverse gate vector are built once. Each accessor
then makes only a bounded number of array probes. The input table is
shared between both entry columns and the class labels. -/
def columns : Columns m (gateList z).length :=
  let gs := gateList z
  let gr := (DenseIndex.run addr gs).slots
  let outs := (DenseIndex.run (Equiv.refl _) (treeLabels f)).slots
  let inv := DenseIndex.keys gs
  let row := inputs some z G (Equiv.refl _) (branchId m)
  let id := fun a => gr[(addr a).val]
  { entry := fun i b => ((getInput row i).entry b).map id
    exit := fun i => ((exitAt some z inv[i.val]).map fun x => outs[x.val]).getD 0
    up := fun i => (parentAt some z inv[i.val]).map id
    tag := fun i b => (getInput row i).classIndex b }

variable {G f z}

namespace Matches

variable (h : Matches A z)

include h

theorem dense_entry (f : Vector ℕ m) (i : Fin m) (b : Bool) :
    (columns G f z).entry i b = GateOrder.numbered h.gates (A.gates.entry i b) := by
  simp only [columns,inputs,getInput,Vector.getElem_ofFn]
  rw [h.entry (branchId m)]
  simp only [GateOrder.numbered,Option.map_map]
  rfl

theorem dense_up (f : Vector ℕ m) (i : Fin (gateList z).length) :
    (columns G f z).up i = GateOrder.numbered h.gates (A.gates.up (h.gates.symm i)) := by
  let g := h.gates.symm i
  change (parentAt some z g.val).map _ = _
  rw [h.up]
  simp only [GateOrder.numbered,Option.map_map]
  rfl

theorem dense_exit (hf : Lists f T) (i : Fin (gateList z).length) :
    (columns G f z).exit i = (hf.outputs (A.gates.exit (h.gates.symm i))).val := by
  let g := h.gates.symm i
  change ((exitAt some z g.val).map _).getD 0 = _
  rw [h.exit]
  rfl

theorem dense_tag (f : Vector ℕ m) (g : Gates.Arc (Fin m) ↥T A.Gate → ℕ) (i : Fin m) :
    (columns G f z).tag i (Gates.firstSide g i) =
      ((A.layout (branchId m)).rowTag g i).val := by
  simp only [columns,inputs,getInput,Vector.getElem_ofFn]
  exact h.tag _ g i


def wiring (h : Matches A z) (hf : Lists f T) :
    Wiring m (treeLabels f).length (gateList z).length :=
  let c := columns G f z
  { entry := c.entry
    exit := c.exit
    up := c.up
    entry_lt := by
      intro i b j hj
      dsimp only [c] at hj
      rw [h.dense_entry,GateOrder.numbered] at hj
      obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hj
      exact (h.gates x).isLt
    exit_lt := by
      intro i
      dsimp only [c]
      rw [h.dense_exit hf]
      exact Fin.isLt _
    up_lt := by
      intro i j hj
      dsimp only [c] at hj
      rw [h.dense_up,GateOrder.numbered] at hj
      obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hj
      exact (h.gates x).isLt }

theorem sections (hf : Lists f T) (d M off : ℕ) (rev : Bool) :
    let w := h.wiring hf
    routingRows (GateOrder.order (Equiv.refl _) hf.outputs h.gates)
      (A.gates.network d M) off rev =
    GateOrder.sections m (treeLabels f).length (gateList z).length d M off rev
      w.entry w.exit w.up := by
  rw [GateOrder.rows]
  dsimp only [wiring]
  rw [show (columns G f z).entry = _ from funext fun i => funext (h.dense_entry f i),
      show (columns G f z).exit = _ from funext (h.dense_exit hf),
      show (columns G f z).up = _ from funext (h.dense_up f)]
  rfl

end Matches

end GraphicMI.Ram.CentroidRoots
