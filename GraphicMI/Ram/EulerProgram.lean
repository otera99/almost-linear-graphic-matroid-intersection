module

public import GraphicMI.Ram.EulerSample
public import GraphicMI.Ram.Entry

/-! Standalone deterministic RAM program for a chosen Euler sample. -/

@[expose] public section
namespace GraphicMI.Ram.Euler
open WordRAM WordRAM.Sep WordRAM.Std MaxFlow.Euler.Indexed

wram_def main (compute : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  r := mem[2]
  i := mem[3]
  z := compute(n,m,4,4+m,4+m+m,len,len+n,len+n+2*m,r,i)
  return len
}

def prog : Program := ⟨[main 1,sampleFlow 2,split 3 4 5 6,prepare,traverse,round,fill]⟩

theorem prog_det : prog.IsDeterministic := by
  intro b hb
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {V A : Type*} {n m r w : ℕ} (ev : V ≃ Fin n) (ea : A ≃ Fin m)
  (tail head : A → V) (g : A → ℕ) (i : Fin (2^r))

def input := [n,m,r,i.val] ++ endpoints ev ea tail ++ endpoints ev ea head ++ table ea g

def output := input ev ea tail head (get ea (sample ev ea tail head r g i)) i

def extra (n m : ℕ) := n+2*m+m

@[simp] theorem input_length : (input ev ea tail head g i).length = 4+m+m+m := by
  simp [input]; omega

@[simp] theorem output_length : (output ev ea tail head g i).length = 4+m+m+m :=
  input_length ..

theorem input_parts :
    let xs := input ev ea tail head g i
    Assn.list 0 (xs ++ List.replicate (extra n m) 0) =
      Assn.list 0 [n,m,r,i.val] * Assn.list 4 (endpoints ev ea tail) *
      Assn.list (4+m) (endpoints ev ea head) * Assn.list (4+m+m) (table ea g) *
      workspace n m xs.length (xs.length+n) (xs.length+n+2*m) := by
  simp only [input,Assn.list_append,List.length_append,show [n,m,r,i.val].length = 4 by rfl,
    endpoints_length,table_length,extra,List.replicate_add,List.length_replicate,workspace,
    Nat.add_assoc,zero_add,mul_assoc]

theorem output_parts :
    Assn.list 0 (output ev ea tail head g i) =
      Assn.list 0 [n,m,r,i.val] * Assn.list 4 (endpoints ev ea tail) *
      Assn.list (4+m) (endpoints ev ea head) *
      Assn.list (4+m+m) (table ea (get ea (sample ev ea tail head r g i))) := by
  simp only [output,input,Assn.list_append,List.length_append,show [n,m,r,i.val].length = 4 by rfl,
    endpoints_length,zero_add]

variable [DecidableEq V] [DecidableEq A]

theorem main_meets (hs : (input ev ea tail head g i).length + extra n m < 2^w)
    (hg : ∀ a, g a < 2^w) :
    Meets w prog 0 (inputSpec (input ev ea tail head g i) (extra n m)
      (output ev ea tail head g i) (sampleTime n m r+100)) := by
  have hp : prog.procs[0]? = some (main 1) := rfl
  have hx := input_length ev ea tail head g i
  have hy := output_length ev ea tail head g i
  unfold extra at hs
  have h := sample_meets ev ea tail head g i (p := prog) (f := 1) (cut := 2) (build := 3)
    (walk := 4) (divide := 5) (clear := 6) rfl rfl rfl rfl rfl rfl (by omega : 2 < 2^w)
    (by omega) hg
  sep_enter
  sep_apply input_parts ev ea tail head g i
  iterate 4 sep_step
  subst n_1 m_1 r_1 i_1
  sep_step from ()
  sep_apply (output_parts ev ea tail head g i).symm
  sep_apply workspace.eq_def n m (input ev ea tail head g i).length
    ((input ev ea tail head g i).length+n) ((input ev ea tail head g i).length+n+2*m)
  sep_run

theorem runs (hs : 4+n+6*m < 2^w) (hg : ∀ a, g a < 2^w)
    (hr : r < 2^w) (hi : i.val < 2^w) (ω : ℕ → Bool) :
    ∃ t, RunsTo w prog (input ev ea tail head g i) ω (output ev ea tail head g i) t ∧
      t ≤ r*(160*n+500*m+280)+122 := by
  have hlen : (input ev ea tail head g i).length + extra n m < 2^w := by
    rw [input_length,extra]; omega
  have hxs : ∀ x ∈ input ev ea tail head g i, x < 2^w := by
    intro x hx
    simp [input,endpoints,table] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    all_goals first | omega | exact hg _
  exact runsTo_inputSpec (main_meets ev ea tail head g i hlen hg) hlen hxs
    (by rw [output_length]; omega) ω

theorem runs_default (ω : ℕ → Bool) :
    let xs := input ev ea tail head g i
    ∃ t, RunsTo (wordSize 2 xs) prog xs ω (output ev ea tail head g i) t ∧
      t ≤ r*(160*n+500*m+280)+122 := by
  let xs := input ev ea tail head g i
  have hall : ∀ x ∈ xs, x < 2^wordSize 2 xs := fun _ h =>
    lt_two_pow_wordSize_of_mem (by decide) h
  have hh : ∀ a, g a < 2^wordSize 2 xs := fun a =>
    hall _ (by simp [xs,input,table]; exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨ea a,by simp⟩))))))
  have hl : n ≤ xs.foldr max 0 := by
    have h : n ∈ xs := by simp [xs,input]
    clear hh hall
    generalize xs = ys at h ⊢
    induction ys with
    | nil => simp at h
    | cons x ys ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  have hs : 4+n+6*m < 2^wordSize 2 xs := by
    apply lt_of_le_of_lt _ (pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) xs)
    rw [show xs.length = _ from input_length ev ea tail head g i]
    nlinarith
  exact runs ev ea tail head g i hs hh (hall _ (by simp [xs,input])) (hall _ (by simp [xs,input])) ω

end GraphicMI.Ram.Euler
