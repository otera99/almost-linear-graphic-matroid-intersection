module

public import GraphicMI.Ram.CentroidAdapter
public import GraphicMI.Ram.CentroidEntries
public import GraphicMI.Ram.WireRows

/-!
# Interpretation of the three sparse hierarchy columns

The exit label (with zero for an empty position), parent's absolute
address and branch label suffice. Depth is not required by the RAM
procedures. The dense IDs in both output arrays start at one.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search.Indexed

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}

abbrev levels (N : ℕ) := 1 + Nat.clog 2 (2*N)

namespace Sparse

variable (z : Matrix n m N) (f : Vector ℕ m)

def maskBit (e : Fin m) := if f[e.val] = 1 then 1 else 0

def edge (i : Fin (cells n N)) := branchId m (exitAt some z (addr.symm i))

def pa (i : Fin (cells n N)) :=
  let q := addr.symm i
  match read some z q.1 q.2 with
  | none => i.val
  | some t => (addr (q.1,t.parent)).val

def branch (i : Fin (cells n N)) :=
  let q := addr.symm i
  branchId m (sideAt some z q.1 q.2)

theorem edge_le (i : Fin (cells n N)) : edge z i ≤ m := by
  unfold edge
  cases exitAt some z (addr.symm i) with
  | none => exact Nat.zero_le _
  | some e => exact e.isLt

theorem pa_lt (i : Fin (cells n N)) : pa z i < cells n N := by
  simp only [pa]
  split
  · exact i.isLt
  · exact Fin.isLt _

theorem labels :
    treeLabels f = (Prefix.kept (maskBit f) m).map (Equiv.refl _).symm := by
  rw [treeLabels,Prefix.full]
  simp [maskBit]

theorem sites : gateList z = (Prefix.kept (edge z) (cells n N)).map addr.symm := by
  rw [gateList,Prefix.full,List.filter_map]
  congr 2
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Function.comp_apply,edge,exitAt]
  cases read some z (addr.symm i).1 (addr.symm i).2 <;> simp [branchId,optIndex]

theorem occupied : Prefix.count (edge z) (cells n N) = (gateList z).length := by
  rw [sites,List.length_map]
  rfl

theorem outputs : Prefix.count (maskBit f) m = (treeLabels f).length := by
  rw [labels,List.length_map]
  rfl

theorem gate_rank (i : Level N) (x : Fin n) :
    Prefix.rank (edge z) (addr (i,x)) =
      optIndex ((gateAt some z i x).map (DenseIndex.position addr (gateList z))) := by
  have h : edge z (addr (i,x)) = branchId m ((read some z i x).map Row.label) := by
    simp [edge,exitAt]
  cases he : read some z i x with
  | none =>
    simp [gateAt,he,Prefix.rank,h,branchId,optIndex]
  | some e =>
    have hh : edge z (addr (i,x)) ≠ 0 := by simp [h,he,branchId,optIndex]
    rw [Prefix.position _ addr (gateList_nodup z) (sites z) hh]
    simp [gateAt,he,optIndex]

theorem entries (i : Level N) (x : Fin n) :
    branch z (EntryScan.cell x i) = branchId m (sideAt some z i x) := by
  change branch z (addr (i,x)) = _
  simp [branch]

end Sparse

namespace Side

open Sparse

variable (L : Side G T N)

theorem outRank (e : ↥T) :
    Prefix.rank (maskBit L.flags) e.val = (L.listed.outputs e).val + 1 := by
  have hh : maskBit L.flags e.val ≠ 0 := by
    have he := (L.listed e.val).mpr e.property
    simp [treeLabels] at he
    simp [maskBit,he]
  exact Prefix.position _ (Equiv.refl _) ((List.nodup_finRange _).filter _) (Sparse.labels _) hh

theorem dense_exit (g : L.shape.Gate) :
    GateScan.outVal (edge L.matrix) (Prefix.rank (maskBit L.flags)) (addr g.val) =
      (L.listed.outputs (L.shape.gates.exit g)).val + 1 := by
  let e := L.shape.gates.exit g
  have he : edge L.matrix (addr g.val) = e.val.val + 1 := by
    rw [edge,Equiv.symm_apply_apply,L.matchesRows.exit]
    rfl
  rw [GateScan.outVal,he,Nat.add_sub_cancel,GateScan.lookup,dite_eq_left e.val.isLt]
  exact L.outRank e

theorem dense_parent (g : L.shape.Gate) :
    GateScan.upVal (pa L.matrix) (Prefix.rank (edge L.matrix)) (addr g.val) =
      optIndex (GateOrder.numbered L.matchesRows.gates (L.shape.gates.up g)) := by
  obtain ⟨t,ht,_,_⟩ := L.matchesRows.row g
  have he : pa L.matrix (addr g.val) = (addr (g.val.1,t.parent)).val := by
    simp [pa,ht]
  rw [GateScan.upVal,he,GateScan.lookup,dite_eq_left (Fin.isLt _)]
  change Prefix.rank _ (addr (g.val.1,t.parent)) = _
  have hu := L.matchesRows.up g
  simp only [parentAt,ht,Option.bind_some] at hu
  rw [gate_rank,hu,Option.map_map]
  rfl

theorem positions (g : Fin (cells n N) → ℕ) :
    (Prefix.kept (edge L.matrix) (cells n N)).map g =
      List.ofFn fun i => g (addr (L.matchesRows.gates.symm i).val) := by
  have he : (gateList L.matrix).map addr = Prefix.kept (edge L.matrix) (cells n N) := by
    rw [sites,List.map_map]
    simp
  rw [← he,List.map_map]
  change _ = List.ofFn fun i => g (addr (DenseIndex.key (gateList L.matrix) i))
  simp only [DenseIndex.key_eq]
  exact (List.map_ofFn (f := (gateList L.matrix).get) (g := g ∘ addr) ▸
    congrArg (List.map (g ∘ addr)) (List.ofFn_get (gateList L.matrix))).symm

theorem exits :
    (Prefix.kept (edge L.matrix) (cells n N)).map
      (GateScan.outVal (edge L.matrix) (Prefix.rank (maskBit L.flags))) =
      L.wiring.exits.map optIndex := by
  rw [L.positions,Wiring.exits,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [L.dense_exit]
  change _ = (columns G L.flags L.matrix).exit i + 1
  rw [L.matchesRows.dense_exit L.listed]

theorem parents :
    (Prefix.kept (edge L.matrix) (cells n N)).map
      (GateScan.upVal (pa L.matrix) (Prefix.rank (edge L.matrix))) =
      L.wiring.parents.map optIndex := by
  rw [L.positions,Wiring.parents,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [L.dense_parent]
  change _ = optIndex ((columns G L.flags L.matrix).up i)
  rw [L.matchesRows.dense_up]

end Side
end GraphicMI.Ram.CentroidRoots
