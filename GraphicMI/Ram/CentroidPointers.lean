module

public import GraphicMI.Ram.CentroidSparse

/-!
# First separating levels, entry IDs and the two update tags

The same RAM pass handles the reverse connector by swapping endpoints.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph TreeCuts Search.Indexed Sparse

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}

def ends (G : LGraph (Fin n) (Fin m)) (b : Bool) := if b then G.dst else G.src

theorem Sparse.bits_mask (T : Finset (Fin m)) :
    List.ofFn (maskBit (bits T)) = (bits T).toList := by
  simp only [bits,Vector.toList_ofFn]
  apply congrArg List.ofFn
  funext i
  by_cases hi : i ∈ T <;> simp [maskBit,hi]

namespace Side

variable (L : Side G T N)

theorem first (e : Fin m) :
    EntryScan.First (branch L.matrix) (G.src e) (G.dst e) (L.shape.layer e) := by
  constructor
  · intro i hi
    obtain ⟨hm,hb⟩ := (L.shape.H.mem_block_succ i _ _).mp
      (L.shape.H.block_subset hi _ (L.shape.inside e))
    rw [entries,entries,L.matchesRows.side,L.matchesRows.side,L.shape.H.root_eq _ _ _ hm]
    exact congrArg (branchId m) hb.symm
  · rw [entries,entries,L.matchesRows.side,L.matchesRows.side,
      L.shape.H.root_eq _ _ _ (L.shape.inside e)]
    exact (branchId m).injective.ne (L.shape.split e)

theorem start_ids (b : Bool) :
    EntryScan.starts (Prefix.rank (edge L.matrix)) (ends G b) L.shape.layer =
      (L.wiring.starts b).map optIndex := by
  rw [EntryScan.starts,Wiring.starts,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change Prefix.rank (edge L.matrix) (addr (L.shape.layer i, ends G b i)) =
    optIndex ((columns G L.flags L.matrix).entry i b)
  rw [gate_rank]
  simp only [columns,getInput,inputs,Vector.getElem_ofFn]
  change _ = optIndex (((makeInput some L.matrix G (branchId m) i).entry b).map _)
  cases b <;> simp only [makeInput,L.matchesRows.split,Input.entry,ends,
    Bool.false_eq_true,↓reduceIte] <;> rfl

def tagList (b : Bool) := List.ofFn fun i => (columns G L.flags L.matrix).tag i b

theorem start_tags (b : Bool) :
    EntryScan.tags (branch L.matrix) (ends G b) (ends G (!b)) L.shape.layer = L.tagList b := by
  rw [EntryScan.tags,tagList]
  apply congrArg List.ofFn
  funext i
  rw [entries,entries]
  simp only [columns,getInput,inputs,Vector.getElem_ofFn]
  change _ = (makeInput some L.matrix G (branchId m) i).classIndex b
  cases b <;> simp [makeInput,L.matchesRows.split,Input.classIndex,Input.side,ends]

theorem first_swapped (e : Fin m) :
    EntryScan.First (branch L.matrix) (G.dst e) (G.src e) (L.shape.layer e) :=
  ⟨fun i h => ((L.first e).before i h).symm,(L.first e).hit.symm⟩

end Side
end GraphicMI.Ram.CentroidRoots
