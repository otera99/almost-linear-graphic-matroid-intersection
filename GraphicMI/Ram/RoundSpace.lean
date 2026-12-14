module

public import GraphicMI.Ram.RoundProgram
import Mathlib.Tactic.Linarith

/-! A fixed layout chosen before counting any gates. Each slot is large
enough for the worst case at the given local edge count and depth. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots Reduction MinCostFlow FlowDriver

def pad (m N : ℕ) := (m+levels N*m+1)*512

def finish (base d : ℕ) := base+2+d+d+d+d+d+d

variable {m n r N w k l c D : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)

theorem pad_side (hn : n ≤ 2*m) :
    Wire.space m (cells n N) ≤ pad m N ∧ space m L.o L.g ≤ pad m N ∧
    L.o ≤ m ∧ L.g ≤ levels N*m := by
  have ht : T.card ≤ m := by simpa using T.card_le_univ
  have ho := L.output_count
  have hg : L.g ≤ levels N*m := L.gate_count.trans (Nat.mul_le_mul_left _ ht)
  have hc : cells n N ≤ levels N*m+levels N*m := by
    rw [← Nat.mul_add,← two_mul]
    exact Nat.mul_le_mul_left _ hn
  have := space_bound m L.o L.g
  rw [Wire.space_eq,pad]
  omega

structure FitsRound (I : Instance) (m N : ℕ) : Prop where
  arcs : I.m ≤ pad m N
  rows : (fields I).length*3 ≤ pad m N

theorem pair_fits (C : CostBuffer m) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hv : (pairData L R C k l 0 0).IsValid) : FitsRound (pairData L R C k l 0 0) m N := by
  obtain ⟨_,_,ho,hg⟩ := pad_side L hn
  obtain ⟨_,_,hu,hv'⟩ := pad_side R hr
  constructor
  swap
  · rw [fields_length _ hv]
    simp only [pairData,pairInstance,circulationRows,
      Instance.m,length_pairEdges,pairLen,doubleLen,sideSize,sideLen,pad]
    omega
  · simp only [pairData,pairInstance,circulationRows,
      Instance.m,length_pairEdges,pairLen,doubleLen,sideLen,pad]
    omega

theorem split_fits (R : Side G U N) (C E : CostBuffer m) (hn : n ≤ 2*m)
    (hv : (splitData L R C E k l 0 0).IsValid) : FitsRound (splitData L R C E k l 0 0) m N := by
  obtain ⟨_,_,ho,hg⟩ := pad_side L hn
  obtain ⟨_,_,hu,hv'⟩ := pad_side R hn
  constructor
  swap
  · rw [fields_length _ hv]
    simp only [splitData,splitInstance,circulationRows,
      Instance.m,length_splitEdges,splitLen,doubleLen,sideSize,sideLen,pad]
    omega
  · simp only [splitData,splitInstance,circulationRows,
      Instance.m,length_splitEdges,splitLen,doubleLen,sideLen,pad]
    omega

private theorem trim {a h d : ℕ} (ha : a ≤ d) :
    Assn.free h d = Assn.free h a * Assn.free (h+a) (d-a) := by
  rw [← Assn.free_add',Nat.add_sub_of_le ha]

theorem slots {d a b e u v x W : ℕ} (h : ℕ)
    (ha : a ≤ d) (hb : b ≤ d) (he : e ≤ d) (hu : u ≤ d) (hv : v ≤ d) (hx : x ≤ d)
    (hw : finish h d ≤ W) :
    Assn.free h (W-h) ≤
      (h ↦ 0) * (h+1 ↦ 0) *
      Assn.free (h+2) a * Assn.free (h+2+d) b * Assn.free (h+2+d+d) e *
      Assn.list (h+2+d+d+d) (List.replicate u 0) *
      Assn.free (h+2+d+d+d+d) v * Assn.free (h+2+d+d+d+d+d) x *
      Assn.free (finish h d) (W-finish h d) * Assn.gc := by
  refine le_trans ?_ (Assn.mul_le_mul_gc (R := Assn.free (h+2+a) (d-a) * Assn.free (h+2+d+b) (d-b) *
    Assn.free (h+2+d+d+e) (d-e) * Assn.free (h+2+d+d+d+u) (d-u) *
    Assn.free (h+2+d+d+d+d+v) (d-v) * Assn.free (h+2+d+d+d+d+d+x) (d-x))
    (by repeat' first | apply Assn.NoDebt.mul | apply Assn.noDebt_free))
  apply le_of_eq
  have hl : W-h = ((d+(d+(d+(d+(d+(d+(W-finish h d)))))))+1)+1 := by
    unfold finish at *
    omega
  rw [hl,Assn.free_succ,Assn.free_succ]
  iterate 6 rw [Assn.free_add']
  rw [trim ha,trim hb,trim he,trim hu,trim hv,trim hx]
  change _ = _ * Assn.free (h+2+d+d+d) u * _ * _ * _ * _
  rw [show h+1+1 = h+2 from rfl]
  unfold finish
  ac_rfl

end GraphicMI.Ram.Project
