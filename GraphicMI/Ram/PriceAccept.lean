module

public import GraphicMI.Ram.RestrictCheck
public import GraphicMI.Ram.SplitCheckCertified

/-! Check the support bitmap of a produced certificate by scanning its
restriction. The mask is shared by the two scans and the returned payload.
The scan uses a private copy and leaves the original arrays unchanged. -/

@[expose] public section

namespace GraphicMI.Ram.PriceAccept
open WordRAM WordRAM.Sep WordRAM.Std
open Restrict (index bitmap)
open SplitCheck (bit bit_eq bit_yes bit_no)

wram_def one (copyP packP scanP : ℕ) (n,m,src,dst,mask,base) {
  v := copyP(mask,base,m)
  k := packP(m,src,dst,base,base+m,base+m+m)
  r := scanP(base+m+m+m+m,n,k,base+m,base+m+m,base+m+m+m)
  if r == k { return 1 } else { return 0 }
}

def space (n m : ℕ) := m+m+m+m+2*n
def cost (n m : ℕ) := scanCost n m + 90*m+180

variable {m n W : ℕ} (G : LGraph (Fin n) (Fin m)) (S : Finset (Fin m))

theorem test : (selected (G.restrict (index S)) S.card).card = S.card ↔ G.Forest S := by
  have h : Presents G (G.restrict (index S)) (Function.Embedding.refl _) (index S) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  rw [selected_forest_iff,h.forest_iff,Restrict.index_image]

noncomputable def oneSpec (W : ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (mask : ℕ) (base : ℕ),
    ⌜args = [n,m,src,dst,mask,base] ∧ base + space n m < 2^W⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) *
    Assn.list mask (bitmap S) * Assn.free base (space n m)
  post _ args v := ⨆ (src : ℕ) (dst : ℕ) (mask : ℕ) (base : ℕ),
    ⌜args = [n,m,src,dst,mask,base] ∧ v = bit (G.Forest S)⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list mask (bitmap S)

theorem separate (n m b : ℕ) :
    Assn.free b (space n m) =
    Assn.list b (List.replicate m 0) * Assn.list (b+m) (List.replicate m 0) *
    Assn.list (b+m+m) (List.replicate m 0) * Assn.list (b+m+m+m) (List.replicate m 0) *
    Assn.list (b+m+m+m+m) (List.replicate (2*n) 0) := by
  simp only [Assn.free,space,List.replicate_add,Assn.list_append,List.length_replicate,add_assoc,mul_assoc]

set_option maxHeartbeats 1800000 in
theorem one_meets {p : Program} {f copyP packP scanP initP findP unionP : ℕ}
    (hw : 1 < 2^W) (hp : p.procs[f]? = some (one copyP packP scanP))
    (hc : p.procs[copyP]? = some copy) (hk : p.procs[packP]? = some Restrict.pack)
    (hs : p.procs[scanP]? = some (scan initP findP unionP))
    (hi : p.procs[initP]? = some ufInit) (hf : p.procs[findP]? = some ufFind)
    (hu : p.procs[unionP]? = some (ufUnion findP)) :
    Meets W p f ((oneSpec G S W).withCost fun _ _ => cost n m) := by
  have hc' := copy_meets (w := W) hc
  have hk' := Restrict.pack_meets G S hw hk
  have hs' := scan_meets (G.restrict (index S)) hw hs hi hf hu
  have hle : S.card ≤ m := S.card_le_univ.trans_eq (by simp)
  have hmask := Restrict.bitmap_length S
  have hsrc := src_length (G.restrict (index S))
  have hdst := dst_length (G.restrict (index S))
  have ht : scanCost n S.card ≤ scanCost n m := Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _
  sep_enter u with hbase
  unfold space at hbase
  sep_apply separate n m base
  sep_step from (bitmap S,List.replicate m 0)
  sep_step from (List.replicate m 0,List.replicate m 0)
  subst k
  sep_apply Assn.list_append (base+m) (srcCells (G.restrict (index S)))
    ((List.replicate m 0).drop S.card)
  sep_apply Assn.list_append (base+m+m) (dstCells (G.restrict (index S)))
    ((List.replicate m 0).drop S.card)
  sep_apply list_split (base+m+m+m) (xs := List.replicate m 0) (h := S.card) (by simpa)
  have hx : ((List.replicate m 0).take S.card).length = S.card := by simp [hle]
  sep_step from (List.replicate (2*n) 0,(List.replicate m 0).take S.card)
  subst r
  unfold cost
  sep_step
  · have := bit_yes ((test G S).mp hcond)
    sep_run
  · have := bit_no (mt (test G S).mpr hcond)
    sep_run

end GraphicMI.Ram.PriceAccept
