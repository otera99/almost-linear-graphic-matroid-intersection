module

public import GraphicMI.Ram.PerturbRank
public import GraphicMI.Ram.SinglePrepare
import Mathlib.Tactic.IntervalCases

/-!
# One comparison-RAM program for ranking and perturbing

The oracle is used only by the initial rank sort. The subsequent two
passes decode the scores and generate the signed costs of the requested
local labels. The sampled zero-based integers are read from the input.
-/

@[expose] public section

namespace GraphicMI.Ram.Perturb
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (sortP decodeP priceP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  N := mem[2]
  R := mem[3]
  wt := mem[4]
  z := sortP(n,len+m+m,len+m+m+n)
  z := decodeP(n,len+m+m+n,wt,len+m+m+n+n,len+m+m+n+n+n)
  z := priceP(m,N,R,0,len+m+m+n+n,len+m+m+n+n+n,5,5+m,len)
  return len+m+m
}

def prog : Program :=
  ⟨[main 7 8 9, msort 2 3 1, Rank.mergeBy 5, copy, Rank.fill 5, .nop, .nop,
    Single.prepare 1 4 6,decodeRank,prepare]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

theorem no_oracle (q : Rank.Queries) {f : ℕ} (hf : f = 8 ∨ f = 9) :
    prog.NoOracle (Rank.oracle q) f := by
  intro g hg
  have hb : g = 8 ∨ g = 9 := by
    induction hg with
    | refl => exact hf
    | @step g j body _ hp hd ih =>
      rcases ih with rfl | rfl <;> simp [prog] at hp <;> subst body <;>
        simp [prepare,decodeRank,forRange,forUp,Stmt.DirectCalls] at hd
  rcases hb with rfl | rfl <;> rfl

variable {n m w N R : ℕ} (q : Rank.Queries) (a : Fin n → ℤ)
  (id : Fin m → Fin n) (ξ : Fin m → Fin R) (weight : Bool)

def extra (n m : ℕ) := m+m+n+n+n+n

def time (n m : ℕ) := msortCost 60 17 n + 180*n + 100*m + 400

def input (N : ℕ) := [n,m,N,R,weight.toNat] ++ indices id ++ draws ξ

def output (N : ℕ) :=
  input id ξ weight N ++ signs (objective a id ξ false N) ++ mags (objective a id ξ false N)

@[simp] theorem input_length (N : ℕ) : (input id ξ weight N).length = 5+m+m := by simp [input]; omega
@[simp] theorem output_length (N : ℕ) : (output a id ξ weight N).length = 5+m+m+m+m := by
  simp [output]; omega

theorem split_input (N : ℕ) :
    let L := (input id ξ weight N).length
    Assn.list 0 (input id ξ weight N ++ List.replicate (extra n m) 0) =
      Assn.list 0 [n,m,N,R,weight.toNat] * Assn.list 5 (indices id) * Assn.list (5+m) (draws ξ) *
      Assn.list L (List.replicate m 0) * Assn.list (L+m) (List.replicate m 0) *
      Assn.list (L+m+m) (List.replicate n 0) * Assn.list (L+m+m+n) (List.replicate n 0) *
      Assn.list (L+m+m+n+n) (List.replicate n 0) *
      Assn.list (L+m+m+n+n+n) (List.replicate n 0) := by
  simp only [input,extra,List.replicate_add,Assn.list_append,List.length_append,
    List.length_replicate,show [n,m,N,R,weight.toNat].length = 5 by rfl,indices_length,draws_length,
    zero_add,Nat.add_assoc,mul_assoc]

theorem split_output (N : ℕ) :
    let L := (input id ξ weight N).length
    let y := objective a id ξ false N
    Assn.list 0 (output a id ξ weight N) =
      Assn.list 0 [n,m,N,R,weight.toNat] * Assn.list 5 (indices id) * Assn.list (5+m) (draws ξ) *
      Assn.list L (signs y) * Assn.list (L+m) (mags y) := by
  simp only [output,input,Assn.list_append,List.length_append,show [n,m,N,R,weight.toNat].length = 5 by rfl,
    indices_length,draws_length,signs_length,zero_add,Nat.add_assoc]

def mainSpec (N : ℕ) : OSpec Unit Unit where
  pre _ args _ := ⌜args = [(input id ξ weight N).length]⌝ * $ (time n m : ℤ) *
    Assn.list 0 (input id ξ weight N ++ List.replicate (extra n m) 0)
  post _ _ _ v _ := ⌜v = (output a id ξ weight N).length⌝ * Assn.list 0 (output a id ξ weight N)

set_option maxHeartbeats 2000000 in
theorem main_meets (hq : Rank.Total q) (he : Encodes a (Rank.scores q n) weight)
    (hN : 0 < N) (ha : ∀ i, (a i).natAbs ≤ N)
    (hs : (input id ξ weight N).length + extra n m < 2^w)
    (hmax : bound N R N < 2^w) :
    OMeets (Rank.oracle q) w prog 0 (mainSpec a id ξ weight N) := by
  have hlen := input_length id ξ weight N
  have hlen' := output_length a id ξ weight N
  unfold extra at hs
  have hw : 2 < 2^w := by omega
  have hscale := Nat.le_mul_of_pos_right (N*R+1) hN
  have hmag : N ≤ (N*R+1)*N := Nat.le_mul_of_pos_left N (Nat.succ_pos (N*R))
  have hb : (N*R+1)*N + R < 2^w := hmax
  have hp : prog.procs[0]? = some (main 7 8 9) := rfl
  have hO : (Rank.oracle q).call 0 = none := rfl
  have hprep := Single.prepare_meets q n hq (p := prog) hw rfl rfl rfl rfl rfl
  have hd := Meets.toOracle rfl (no_oracle q (f := 8) (.inl rfl))
    (decodeRank_meets a (Rank.scores q n) weight rfl he (by omega : 1 < 2^w)
      (fun i => (ha i).trans_lt (by omega)))
  have ht := Meets.toOracle rfl (no_oracle q (f := 9) (.inr rfl))
    (prepare_meets a id ξ false rfl hN ha (by omega : 1 < 2^w) (by omega) hmax)
  sep_enter
  sep_apply split_input id ξ weight N
  iterate 5 sep_step
  subst n_1 m_1 N_1 R_1 wt
  sep_step from ()
  sep_step from (List.replicate n 0,List.replicate n 0)
  sep_step from (List.replicate m 0,List.replicate m 0)
  sep_apply (split_output a id ξ weight N).symm
  sep_run
  unfold time
  omega

end GraphicMI.Ram.Perturb
