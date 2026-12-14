module

public import GraphicMI.Ram.Single
public import GraphicMI.Ram.Compact

/-!
# One forest from original vertex names

The first sort groups the endpoint identifiers and assigns compact
numbers. The second sort uses only comparisons of input labels. Both
sorts, union-find, and scattering the filtered bitmap run in one heap.
-/

@[expose] public section

namespace GraphicMI.Ram.Single.Raw
open Rank WordRAM WordRAM.Sep WordRAM.Std

wram_def main (tagP sortP compactP prepP gatherP scanP scatterP : ℕ) (len) {
  m := mem[1]
  l := m+m
  z := tagP(2,l,len)
  z := sortP(len,len+l*2,l,2,0)
  n := compactP(len,l,2)
  mem[0] := n
  a := len+l*2+l*2
  z := prepP(m,a,a+m)
  z := gatherP(m,2,2+m,a,a+m+m,a+m+m+m)
  z := scanP(a+m+m+m+m+m,n,m,a+m+m,a+m+m+m,a+m+m+m+m)
  z := scatterP(m,a,a+m,a+m+m+m+m,2)
  return 2+m
}

def prog : Program :=
  ⟨[main 14 15 16 7 8 10 9, msort 2 3 1, mergeBy 5, copy, Rank.fill 5, .nop, .nop,
    prepare 1 4 6, gather, scatter, scan 11 12 13, ufInit, ufFind, ufUnion 12,
    Compact.tag, msortRec 17 18 15, Compact.scatter, mergeRec 19, copy, copySlice]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

set_option maxHeartbeats 800000 in
theorem no_oracle (q : Queries) {f : ℕ} (hl : 8 ≤ f) (hu : f ≤ 19) :
    prog.NoOracle (oracle q) f := by
  intro g hg
  have hb : 8 ≤ g ∧ g ≤ 19 := by
    induction hg with
    | refl => exact ⟨hl,hu⟩
    | @step g j body _ hp hd ih =>
      obtain ⟨hg,hg'⟩ := ih
      interval_cases g <;>
        simp [prog] at hp <;> subst body <;>
        simp [gather,scatter,scan,ufInit,ufFind,ufUnion,Compact.tag,Compact.scatter,msortRec,
          mergeRec,copy,copySlice,forRange,forUp,Stmt.DirectCalls] at hd
      all_goals omega
  obtain ⟨h₁,h₂⟩ := hb
  interval_cases g <;> rfl

def extra (n m : ℕ) := Compact.extra (m+m) + Single.extra n m

def cost (n m : ℕ) := Compact.cost (m+m) + Single.cost n m

variable {n m : ℕ} (q : Queries) (key : Fin (m+m) → ℕ)
  (H : LGraph (Fin n) (Fin m))

theorem split_input (n : ℕ) :
    let l := m+m
    let b := (Compact.input key).length
    let a := b+l*2+l*2
    Assn.list 0 (Compact.input key ++ List.replicate (extra n m) 0) =
      Assn.list 0 [0,m] * Assn.list 2 (List.ofFn key) *
      Assn.list b (List.replicate (l*2) 0) * Assn.list (b+l*2) (List.replicate (l*2) 0) *
      Assn.list a (List.replicate m 0) * Assn.list (a+m) (List.replicate m 0) *
      Assn.list (a+m+m) (List.replicate m 0) * Assn.list (a+m+m+m) (List.replicate m 0) *
      Assn.list (a+m+m+m+m) (List.replicate m 0) * Assn.list (a+m+m+m+m+m) (List.replicate (2*n) 0) := by
  dsimp only
  rw [Assn.list_append,zero_add]
  simp only [Compact.input,extra,Compact.extra,Single.extra,List.replicate_add,Assn.list_append,
    List.length_append,List.length_ofFn,List.length_replicate,List.length_cons,List.length_nil,
    zero_add,Nat.add_assoc,mul_assoc]

theorem split_compacted (hc : Compact.compacted key = srcCells H ++ dstCells H) :
    Assn.list 2 (Compact.compacted key) =
      Assn.list 2 (srcCells H) * Assn.list (2+m) (dstCells H) := by
  rw [hc,Assn.list_append,src_length]

noncomputable def mainSpec : OSpec Unit Unit where
  pre _ args _ := ⌜args = [(Compact.input key).length]⌝ * $ (cost n m : ℤ) *
    Assn.list 0 (Compact.input key ++ List.replicate (extra n m) 0)
  post _ _ _ v _ := ⌜v = (result q H).length⌝ * Assn.list 0 (result q H)

set_option maxHeartbeats 2400000 in
theorem main_meets (hq : Total q) {w : ℕ}
    (hc : Compact.compacted key = srcCells H ++ dstCells H)
    (hn : (Compact.names key).card = n)
    (hs : (Compact.input key).length + extra n m < 2^w) :
    OMeets (oracle q) w prog 0 (mainSpec q key H) := by
  have hlen := Compact.input_length key
  have hout := result_length q H
  unfold extra Compact.extra Single.extra at hs
  have hw : 2 < 2^w := by omega
  have hw' : 1 < 2^w := by omega
  have hp : prog.procs[0]? = some (main 14 15 16 7 8 10 9) := rfl
  have hO : (oracle q).call 0 = none := rfl
  have htag := Meets.toOracle rfl (no_oracle q (f := 14) (by decide) (by decide))
    (Compact.tag_meets key hw rfl)
  have hsort := Meets.toOracle rfl (no_oracle q (f := 15) (by decide) (by decide))
    (GraphicMI.Ram.sort_meets (mg := 17) (cp := 18) (cs := 19) (w := w) rfl rfl rfl rfl)
  have hsct := Meets.toOracle rfl (no_oracle q (f := 16) (by decide) (by decide))
    (Compact.scatter_meets key hw rfl)
  have hU := Compact.pairs_uniform key
  have hL := Compact.pairs_length key
  have hprep := prepare_meets q m hq (p := prog) (w := w) hw rfl rfl rfl rfl rfl
  have hgath := Meets.toOracle rfl (no_oracle q (f := 8) (by decide) (by decide))
    (gather_meets q H hw' rfl)
  have hscan := Meets.toOracle rfl (no_oracle q (f := 10) (by decide) (by decide))
    (scan_meets (sorted q H) (initP := 11) (findP := 12) (unionP := 13) hw' rfl rfl rfl rfl)
  have hscat := Meets.toOracle rfl (no_oracle q (f := 9) (by decide) (by decide))
    (scatter_meets q H hw' rfl)
  sep_enter
  sep_apply split_input key n
  iterate 2 sep_step
  subst m_1
  sep_step
  sep_step from (Compact.pairs key, _, 2, 0)
  sep_step from ()
  sep_step
  subst n_1
  sep_apply split_compacted key H hc
  sep_step
  sep_step from ()
  sep_step from ()
  sep_step from (List.replicate (2*n) 0,List.replicate m 0)
  sep_step from ()
  sep_apply (split_result q H).symm
  sep_run
  rw [cost,Compact.cost,Single.cost,hL]
  omega

end GraphicMI.Ram.Single.Raw
