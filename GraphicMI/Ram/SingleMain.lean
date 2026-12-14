module

public import GraphicMI.Ram.SinglePrepare
public import GraphicMI.Ram.SingleGather
public import GraphicMI.Ram.SingleScatter

/-!
# The one-forest case on the comparison word RAM

The real comparison sort and its score array are used in place. Neither
the sorted records nor a second invocation are provided by the caller.
-/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank WordRAM WordRAM.Sep WordRAM.Std

wram_def main (prepP gatherP scanP scatterP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  z := prepP(m,len,len+m)
  z := gatherP(m,2,2+m,len,len+m+m,len+m+m+m)
  z := scanP(len+m+m+m+m+m,n,m,len+m+m,len+m+m+m,len+m+m+m+m)
  z := scatterP(m,len,len+m,len+m+m+m+m,2)
  return 2+m
}

def prog : Program :=
  ⟨[main 7 8 10 9, msort 2 3 1, mergeBy 5, copy, Rank.fill 5, .nop, .nop,
    prepare 1 4 6, gather, scatter, scan 11 12 13, ufInit, ufFind, ufUnion 12]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> wram_no_rand

theorem no_oracle (q : Queries) {f : ℕ} (hl : 8 ≤ f) (hu : f ≤ 13) :
    prog.NoOracle (oracle q) f := by
  intro g hg
  have hb : 8 ≤ g ∧ g ≤ 13 := by
    induction hg with
    | refl => exact ⟨hl,hu⟩
    | @step g j body _ hp hd ih =>
      obtain ⟨hg,hg'⟩ := ih
      interval_cases g <;>
        simp [prog] at hp <;> subst body <;>
        simp [gather,scatter,scan,ufInit,ufFind,ufUnion,forRange,forUp,Stmt.DirectCalls] at hd
      all_goals omega
  obtain ⟨h₁,h₂⟩ := hb
  interval_cases g <;> rfl

def extra (n m : ℕ) := m+m+m+m+m+2*n

def cost (n m : ℕ) := msortCost 60 17 m + 215*m + scanCost n m + 300

variable {n m : ℕ} (q : Queries) (H : LGraph (Fin n) (Fin m))

noncomputable def result := [n,m] ++ Restrict.bitmap (chosen q H)

@[simp] theorem result_length : (result q H).length = 2+m := by
  rw [result,List.length_append,Restrict.bitmap_length]
  rfl

theorem split_input :
    let a := (encode H).length
    Assn.list 0 (encode H ++ List.replicate (extra n m) 0) =
      Assn.list 0 [n,m] * Assn.list 2 (srcCells H) * Assn.list (2+m) (dstCells H) *
      Assn.list a (List.replicate m 0) * Assn.list (a+m) (List.replicate m 0) *
      Assn.list (a+m+m) (List.replicate m 0) * Assn.list (a+m+m+m) (List.replicate m 0) *
      Assn.list (a+m+m+m+m) (List.replicate m 0) * Assn.list (a+m+m+m+m+m) (List.replicate (2*n) 0) := by
  dsimp only
  rw [Assn.list_append,zero_add]
  simp only [encode,extra,List.replicate_add,Assn.list_append,List.length_append,src_length,
    List.length_replicate,List.length_cons,List.length_nil,zero_add,Nat.add_assoc,mul_assoc]
  simp only [show (2 : ℕ) = 1+1 by rfl,Nat.add_assoc]

theorem split_result :
    Assn.list 0 (result q H) =
      Assn.list 0 [n,m] * Assn.list 2 (Restrict.bitmap (chosen q H)) := by
  rw [result,Assn.list_append]
  rfl

noncomputable def mainSpec : OSpec Unit Unit where
  pre _ args _ := ⌜args = [(encode H).length]⌝ * $ (cost n m : ℤ) *
    Assn.list 0 (encode H ++ List.replicate (extra n m) 0)
  post _ _ _ v _ := ⌜v = (result q H).length⌝ * Assn.list 0 (result q H)

set_option maxHeartbeats 1800000 in
theorem main_meets (hq : Total q) {w : ℕ} (hs : (encode H).length + extra n m < 2^w) :
    OMeets (oracle q) w prog 0 (mainSpec q H) := by
  have hlen := encode_length H
  have hout := result_length q H
  unfold extra at hs
  have hw : 1 < 2^w := by omega
  have hp : prog.procs[0]? = some (main 7 8 10 9) := rfl
  have hO : (oracle q).call 0 = none := rfl
  have hprep := prepare_meets q m hq (p := prog) (w := w) (by omega) rfl rfl rfl rfl rfl
  have hgath := Meets.toOracle rfl (no_oracle q (f := 8) (by decide) (by decide))
    (gather_meets q H hw rfl)
  have hscan := Meets.toOracle rfl (no_oracle q (f := 10) (by decide) (by decide))
    (scan_meets (sorted q H) (initP := 11) (findP := 12) (unionP := 13) hw rfl rfl rfl rfl)
  have hscat := Meets.toOracle rfl (no_oracle q (f := 9) (by decide) (by decide))
    (scatter_meets q H hw rfl)
  sep_enter
  sep_apply split_input H
  iterate 2 sep_step
  subst m_1 n_1
  sep_step from ()
  sep_step from ()
  sep_step from (List.replicate (2*n) 0,List.replicate m 0)
  sep_step from ()
  sep_apply (split_result q H).symm
  sep_run
  unfold cost
  omega

end GraphicMI.Ram.Single
