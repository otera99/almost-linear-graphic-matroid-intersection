module

public import GraphicMI.Ram.NetworkProc
public import GraphicMI.Ram.Entry
public import WordRAM.Module

/-! A standalone linked word-RAM program. Its input and output are
ordinary fixed-width tables. No caller supplies an encoding length,
limb size or solver workspace. -/

@[expose] public section
namespace GraphicMI.Ram.FlowDriver
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

wram_def main (go : ℕ) (len) {
  m := mem[1]
  n := mem[2]
  v := go(3+m,3,n,len)
  return 3+m
}

def front : List Stmt :=
  [main 1,runNetwork 2 11 9,encodeInstance 3 4 6,countBits 4,log2 5,bitLength,
    emitAll 7,writeField 8,writeInt,readFlow 10,readNat]

def prog (Q : Program) (c : ℕ) : Program := ⟨front ++ runner Q c 11⟩

theorem linked (Q : Program) (c : ℕ) : (prog Q c).HasAt 11 (runner Q c 11) := by
  exact Program.hasAt_append_right (l₁ := front) (Program.hasAt_self _)

def result (N : ℕ) (I : Instance) (xs : List ℕ) :=
  N :: I.m :: (fields I).length :: xs

def input (N : ℕ) (I : Instance) :=
  result N I (List.replicate I.m 0 ++ Field.rows (fields I))

theorem input_length (N : ℕ) (I : Instance) :
    (input N I).length = 3 + I.m + (fields I).length * 3 := by
  simp only [input,result,List.length_cons,List.length_append,List.length_replicate,Field.rows_length]
  omega

theorem split_result (N : ℕ) (I : Instance) (xs : List ℕ) :
    Assn.list 0 (result N I xs) =
      (0 ↦ N) * (1 ↦ I.m) * (2 ↦ (fields I).length) * Assn.list 3 xs := by
  simp only [result,Assn.list_cons,mul_assoc]

theorem split_input (N w : ℕ) (I : Instance) :
    Assn.list 0 (input N I ++ List.replicate (2^w - (input N I).length) 0) =
      (0 ↦ N) * (1 ↦ I.m) * (2 ↦ (fields I).length) * Assn.list 3 (List.replicate I.m 0) *
      Assn.list (3+I.m) (Field.rows (fields I)) *
      Assn.free (input N I).length (2^w - (input N I).length) := by
  rw [Assn.list_append,zero_add]
  unfold input
  rw [split_result,Assn.list_append,List.length_replicate,← mul_assoc]
  rfl

variable {Q : Program} {c D N time w : ℕ} {args : List Expr}
    {I : Instance} {out xs : List ℕ}

theorem main_meets (host : Hosted Q c D N args I out time) (hx : Readback I out xs)
    (hw : w ≤ bits N / 4000 * bits N)
    (hu : I.maxCapacity < 2^w) (hk : 2^I.limbWidth < 2^w)
    (hr : (input N I).length + I.encode.length + 2^(wordSize c I.encode + 1) + 2 ≤ 2^w) :
    Meets w (prog Q c) 0 (inputSpec (input N I) (2^w-(input N I).length)
      (result N I xs) (time-32+30)) := by
  have hp : (prog Q c).procs[0]? = some (main 1) := rfl
  have hgo := host.runNetwork_meets hx hw hu hk (f := 1) (en := 2) (rd := 9)
    (cnt := 3) (lg := 4) (bl := 5) (emit := 6) (one := 7) (wr := 8) (r := 10)
    rfl rfl rfl rfl rfl rfl rfl rfl (linked Q c) rfl rfl
  have hpos : 1 ≤ 2^wordSize c I.encode := Nat.one_le_two_pow
  have hlen := input_length N I
  have hy := List.length_replicate (n := I.m) (a := (0:ℕ))
  have hres : (result N I xs).length = 3+I.m := by
    simp only [result,List.length_cons,hx.2.1]
    omega
  sep_enter
  sep_apply split_input N w I
  sep_step
  sep_step
  subst_vars
  sep_step from (List.replicate I.m 0)
  sep_apply (split_result N I xs).symm
  sep_run

theorem runs (host : Hosted Q c D N args I out time) (hx : Readback I out xs)
    (hw : w ≤ bits N / 4000 * bits N)
    (hu : I.maxCapacity < 2^w) (hk : 2^I.limbWidth < 2^w)
    (hr : (input N I).length + I.encode.length + 2^(wordSize c I.encode + 1) + 2 ≤ 2^w)
    (hword : ∀ x ∈ input N I, x < 2^w) (ω : ℕ → Bool) :
    ∃ t, RunsTo w (prog Q c) (input N I) ω (result N I xs) t ∧ t ≤ time := by
  have hpos : 1 ≤ 2^wordSize c I.encode := Nat.one_le_two_pow
  obtain ⟨t,hrun,ht⟩ := runsTo_inputSpec_le (main_meets host hx hw hu hk hr) (by omega) (by omega) hword
    (by simp [result]) ω
  obtain ⟨hv,_,⟨_,_,_,hcost⟩,_⟩ := host
  have ha := hv.2 w hw
  unfold chargeTime at hcost
  unfold readTime at ha
  exact ⟨t,hrun,by omega⟩

end GraphicMI.Ram.FlowDriver
