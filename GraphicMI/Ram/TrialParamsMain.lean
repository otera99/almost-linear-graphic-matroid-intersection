module

public import GraphicMI.Ram.TrialParams
public import GraphicMI.Ram.Entry

/-! The parameter block also runs as a standalone deterministic program. -/

@[expose] public section
namespace GraphicMI.Ram.TrialParams
open WordRAM WordRAM.Sep

wram_def main (fill : ℕ) (len) {
  q := fill(mem[0],mem[1],mem[2],mem[3],mem[4],len)
  return len+11
}

def program : Program := ⟨[main 1] ++ block 1⟩

theorem program_det : program.IsDeterministic := by
  intro s hs
  simp only [program,List.mem_append,List.mem_singleton] at hs
  rcases hs with rfl | h
  · wram_no_rand
  · exact no_rand _ _ h

variable {N b d A k l w : ℕ}

theorem main_meets (hN : 2 ≤ N) (hA : A ≤ N^d) (hk : 0 < k) (hl : 0 < l)
    (hk' : k ≤ N) (hl' : l ≤ N) (hw : width N b d ≤ w) :
    Meets w program 0 (inputSpec [N,b,A,k,l] 11 ([N,b,A,k,l] ++ output N b A k l)
      (time b w + 40)) := by
  have h0 : program.procs[0]? = some (main 1) := rfl
  have h1 : program.HasAt 1 (block 1) :=
    Program.hasAt_append_right (l₁ := [main 1]) (Program.hasAt_self _)
  have ht := compute_meets h1 hN hA hk hl hk' hl' hw
  have hs := (fits hN hA hk' hl' hw).small
  have hi : Assn.list 0 ([N,b,A,k,l] ++ List.replicate 11 0) =
      Assn.list 0 [N,b,A,k,l] * Assn.free 5 11 := by
    rw [Assn.list_append]
    rfl
  have ho : Assn.list 0 ([N,b,A,k,l] ++ output N b A k l) =
      Assn.list 0 [N,b,A,k,l] * Assn.list 5 (output N b A k l) := by
    rw [Assn.list_append]
    rfl
  sep_enter
  sep_apply hi
  rw [show [N,b,A,k,l].length = 5 by rfl]
  sep_step from ()
  sep_apply ho.symm
  sep_run

theorem runs (hN : 2 ≤ N) (hA : A ≤ N^d) (hk : 0 < k) (hl : 0 < l)
    (hk' : k ≤ N) (hl' : l ≤ N) (b : ℕ) (ω : ℕ → Bool) :
    let xs := [N,b,A,k,l]
    let w := wordSize (2*b+d+20) xs
    ∃ t, RunsTo w program xs ω (xs ++ output N b A k l) t ∧
      t ≤ 100*w+20*b+542 := by
  let xs := [N,b,A,k,l]
  let w := wordSize (2*b+d+20) xs
  have hn : N ≤ xs.length+xs.foldr max 0+2 := by simp [xs]; omega
  have hw : width N b d ≤ w :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hn) _)
  have hs := (fits hN hA hk' hl' hw).small
  exact runsTo_inputSpec (main_meets hN hA hk hl hk' hl' hw)
    hs (fun _ h => lt_two_pow_wordSize_of_mem (by omega) h)
    (by simp [output]) ω

end GraphicMI.Ram.TrialParams
