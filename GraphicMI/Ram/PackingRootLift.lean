module

public import GraphicMI.Ram.PackingRootFrame
public import GraphicMI.Ram.FreshPairRoot
public import GraphicMI.Ram.CentroidSlice

/-! Lift both indexed colorings, not just their common selected set.
The packet lists already contain the global edge names. In particular
this change of the proof's index type requires no RAM instructions. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep Normalize LGraph Fresh.Driver
open Child (graph)

variable {m n r k l : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
  (S : Finset (Fin m)) {I : Finset (Fin S.card)}

def blocks (B : (graph G S).Blocks k I) : G.Blocks k (I.map (Restrict.index S)) where
  assign i := (B.assign i).map (Restrict.index S)
  independent i := by
    obtain ⟨_,he⟩ := Child.local_presentation G S
    exact (he.forest_iff _).mp (B.independent i)
  separate _ _ hij := (Finset.disjoint_map _).mpr (B.separate hij)
  covers e := by
    simp only [Finset.mem_map,B.covers]
    constructor
    · rintro ⟨a,⟨i,hi⟩,rfl⟩
      exact ⟨i,a,hi,rfl⟩
    · rintro ⟨i,a,hi,rfl⟩
      exact ⟨a,⟨i,hi⟩,rfl⟩

abbrev Pair (k l : ℕ) := (graph G (live G H)).DoublePacking (graph H (live G H)) k l

def lift (Z : Pair G H k l) : G.DoublePacking H k l :=
  ⟨Z.labels.map (Restrict.index (live G H)),blocks G _ Z.left,blocks H _ Z.right⟩

theorem lift_optimal (a : Fin m → ℤ) {Z : Pair G H k l}
    (hz : Z.Optimal (a ∘ Restrict.index (live G H))) : (lift G H Z).Optimal a := by
  let S := live G H
  obtain ⟨_,hG⟩ := Child.local_presentation G S
  obtain ⟨_,hH⟩ := Child.local_presentation H S
  refine ⟨(lift G H Z).left.packing,(lift G H Z).right.packing,?_⟩
  intro J hj
  have hs : J ⊆ S := fun i hi => (mem_live G H _).mpr ⟨hj.1.no_loop hi,hj.2.no_loop hi⟩
  let K := Finset.univ.filter (fun i => Restrict.index S i ∈ J)
  have he : K.map (Restrict.index S) = J := by
    have h := congrArg (Finset.filter (fun i => i ∈ J)) (Restrict.index_image S)
    rw [Finset.filter_map] at h
    exact h.trans (Finset.filter_mem_eq_inter |>.trans (Finset.inter_eq_right.mpr hs))
  have hk := (hG.packing k K).mpr (he.symm ▸ hj.1)
  have hl := (hH.packing l K).mpr (he.symm ▸ hj.2)
  change _ ≤ ∑ i ∈ Z.labels.map (Restrict.index S), a i
  rw [← he,Finset.sum_map,Finset.sum_map]
  exact hz.2.2 K ⟨hk,hl⟩

theorem lift_record (dst : ℕ) (J : Finset (Fin S.card)) :
    record (fun i => (Restrict.index S i).val) dst J ≤ record Fin.val dst (J.map (Restrict.index S)) := by
  unfold record
  rw [Assn.iSup_le_iff']
  intro x
  rw [Assn.iSup_le_iff']
  intro c
  rw [Assn.iSup_le_iff']
  intro f
  refine Assn.le_iSup_of x (Assn.le_iSup_of c (Assn.le_iSup_of (f.trans (Restrict.index S)) ?_))
  rw [Assn.pure_mul_le]
  intro hf
  rw [← hf,Finset.map_map,Assn.pure_of_holds rfl,one_mul]
  exact le_rfl

theorem lift_records (dst : ℕ) (L : List (Finset (Fin S.card))) :
    Fresh.Driver.records (fun i => (Restrict.index S i).val) dst L ≤
      Fresh.Driver.records Fin.val dst (L.map (Finset.map (Restrict.index S))) := by
  induction L generalizing dst with
  | nil => exact le_rfl
  | cons J L ih =>
    rw [Fresh.Driver.records,List.map_cons,Fresh.Driver.records]
    exact Assn.mul_le_mul_of_le (lift_record S dst J) (ih _)

theorem lift_receipt (B : (graph G S).Blocks k I) (dst : ℕ) :
    receipt (fun i => (Restrict.index S i).val) dst (some B) ≤
      receipt Fin.val dst (some (blocks G S B)) := by
  have h := lift_records S dst (List.ofFn B.assign)
  rw [List.map_ofFn] at h
  exact h

theorem lift_pair (Z : Option (Pair G H k l)) (dst : ℕ) :
    Machine.pairReceipt (name G H) dst Z ≤
      Machine.pairReceipt Fin.val dst (Z.map (lift G H)) := by
  cases Z with
  | none => exact le_rfl
  | some B =>
    exact Assn.mul_le_mul_of_le (lift_receipt G _ B.left dst) (lift_receipt H _ B.right (dst+2*k))

end GraphicMI.Ram.PackingRoot
