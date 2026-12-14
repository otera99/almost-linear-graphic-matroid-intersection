module

public import GraphicMI.Ram.DenseCount
public import GraphicMI.Ram.DenseNames
public import WordRAM.Std.Sort

/-!
# A linear Word RAM verifier for a dense vertex certificate

Input consists of n,m,k, the compact and original endpoint columns,
and an n-bit subset certificate. We return a decision bit, the two
cardinalities in the density inequality and the original names of
all marked vertices, each once.
-/

@[expose] public section

namespace GraphicMI.Ram.Density
open WordRAM WordRAM.Sep WordRAM.Std

def status (k j r : ℕ) : ℕ := if 2 ≤ j ∧ k*(j-1) < r then 1 else 0

wram_def judge (k, j, r) {
  if j < 2 { return 0 }
  if k*(j-1) < r { return 1 }
  return 0
}

def judgeSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (k : ℕ) (j : ℕ) (r : ℕ),
    ⌜args = [k,j,r] ∧ k*(j-1) < 2^w⌝
  post _ args v := ⨆ (k : ℕ) (j : ℕ) (r : ℕ),
    ⌜args = [k,j,r] ∧ v = status k j r⌝

theorem judge_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2^w)
    (hp : p.procs[f]? = some judge) :
    Meets w p f ((judgeSpec w).withCost fun _ _ => 40) := by
  sep_enter
  sep_run <;> unfold status <;> split <;> omega

wram_def main (edgeP recoverP emitP judgeP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  k := mem[2]
  l := m+m
  r := edgeP(m,3,3+m,3+l+l)
  z := recoverP(l,3,3+l,len)
  j := emitP(n,len,3+l+l,3)
  ok := judgeP(k,j,r)
  mem[0] := ok
  mem[1] := j
  mem[2] := r
  return 3+j
}

def prog : Program := ⟨[main 1 2 3 4,edges,recover,emit,judge]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m : ℕ} (G : LGraph (Fin n) (Fin m)) (name : Fin n → ℕ)
  (S : Finset (Fin n)) (k : ℕ)

def input := [n,m,k] ++ List.ofFn (fun i => (ends G i).val) ++
  List.ofFn (name ∘ ends G) ++ Restrict.bitmap S

def output := [status k S.card (G.internal S).card,S.card,(G.internal S).card] ++ emitted name S

@[simp] theorem input_length :
    (input G name S k).length = 3+(m+m)+(m+m)+n := by
  simp only [input,List.length_append,List.length_ofFn,Restrict.bitmap_length]
  rfl

@[simp] theorem output_length : (output G name S k).length = 3+S.card := by
  rw [output,List.length_append,emitted_length]
  rfl

theorem split_input :
    Assn.list 0 (input G name S k ++ List.replicate n 0) =
      Assn.list 0 [n,m,k] * Assn.list 3 (srcCells G) * Assn.list (3+m) (dstCells G) *
      Assn.list (3+(m+m)) (List.ofFn (name ∘ ends G)) *
      Assn.list (3+(m+m)+(m+m)) (Restrict.bitmap S) *
      Assn.list (input G name S k).length (List.replicate n 0) := by
  rw [Assn.list_append,zero_add]
  have h : Assn.list 3 (List.ofFn (fun i => (ends G i).val)) =
      Assn.list 3 (srcCells G) * Assn.list (3+m) (dstCells G) := by
    rw [ends_columns,list_join 3 (src_length G)]
  unfold input
  rw [Assn.list_append,Assn.list_append,Assn.list_append]
  simp only [zero_add,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
  rw [h,mul_assoc _ (Assn.list 3 _)]

theorem split_output :
    Assn.list 0 (output G name S k) =
       Assn.list 0 [status k S.card (G.internal S).card,S.card,(G.internal S).card] *
       Assn.list 3 (emitted name S) := by
  rw [output,Assn.list_append]
  rfl

theorem join_ends :
    Assn.list 3 (srcCells G) * Assn.list (3+m) (dstCells G) =
      Assn.list 3 (List.ofFn fun i => (ends G i).val) := by
  rw [list_join 3 (src_length G),ends_columns]

set_option maxHeartbeats 1800000 in
theorem main_meets (hi : Function.Surjective (ends G)) {w : ℕ}
    (hs : (input G name S k).length + n < 2^w) (hk : k*(S.card-1) < 2^w) :
    Meets w prog 0 (inputSpec (input G name S k) n (output G name S k) (130*m+50*n+220)) := by
  have hp : prog.procs[0]? = some (main 1 2 3 4) := rfl
  have hlen := input_length G name S k
  have hout := output_length G name S k
  have hn := small G hi
  have hcnt := edges_meets G S (p := prog) (w := w) (f := 1) (by omega) rfl
  have hrec := recover_meets (ends G) name hi (p := prog) (w := w) (f := 2) (by omega) rfl
  have hemit := emit_meets name S (p := prog) (w := w) (f := 3) (by omega) rfl
  have hjdg := judge_meets (p := prog) (w := w) (f := 4) (by omega) rfl
  have hi' : n ≤ (List.ofFn fun i => (ends G i).val).length := by simpa using hn
  have hu : ((List.ofFn fun i => (ends G i).val).take n).length = n := by simp [hn]
  have hS : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
  sep_enter
  sep_apply split_input G name S k
  iterate 4 sep_step
  subst n_1 m_1 k_1
  sep_step from ()
  sep_apply join_ends G
  sep_step from ()
  sep_apply list_split 3 hi'
  sep_step
  subst j
  sep_step from ()
  iterate 3 sep_step
  subst r ok
  sep_apply (split_output G name S k).symm
  sep_run

theorem runs (hi : Function.Surjective (ends G)) (ω : ℕ → Bool) :
    ∃ t, RunsTo (wordSize 2 (input G name S k)) prog (input G name S k) ω (output G name S k) t ∧
      t ≤ 230*m+222 := by
  have h := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) (input G name S k)
  have hm : k ≤ (input G name S k).foldr max 0 := by simp [input]
  have hn := small G hi
  have hlen := input_length G name S k
  have hS : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
  have hk : k*(S.card-1) < 2 ^ wordSize 2 (input G name S k) := by
    refine lt_of_le_of_lt ?_ h
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hs : (input G name S k).length + n < 2 ^ wordSize 2 (input G name S k) := by
    refine lt_of_le_of_lt ?_ h
    apply le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) 2) 2)
    rw [hlen]
    nlinarith
  obtain ⟨t,hr,ht⟩ := runsTo_inputSpec (main_meets G name S k hi hs hk) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) (by simp) ω
  exact ⟨t,hr,by omega⟩

end GraphicMI.Ram.Density
