module

public import GraphicMI.Ram.PriceColumns
public import GraphicMI.Ram.EmptyEntry

/-! In-place conversion to the three columns required by SplitCheck. -/

@[expose] public section

namespace GraphicMI.Ram.PriceColumns
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (computeP : ℕ) (len) {
  m := mem[len-1]
  bound := mem[len-2]
  k := mem[len-3]
  s := mem[m+m+m+k]
  z := computeP(m,bound,s,0,m,m+m+m)
  return m+m+m
}

def prog : Program := ⟨[main 1,compute]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> wram_no_rand

variable {n m d : ℕ} (B : ℕ) (a idx : Fin m → ℕ) (S : Finset (Fin m))
  (D : Fin n → ℕ) (k : Fin n)

def input := List.ofFn a ++ List.ofFn idx ++ Restrict.bitmap S ++ List.ofFn D ++ [k.val,B,m]
def result := List.ofFn (left B (D k) a idx D) ++ List.ofFn (right B (D k) a idx D) ++
  Restrict.bitmap S

@[simp] theorem input_length : (input B a idx S D k).length = m+m+m+n+3 := by
  simp only [input,List.length_append,List.length_ofFn,Restrict.bitmap_length]
  rfl

@[simp] theorem result_length : (result B a idx S D k).length = m+m+m := by
  simp only [result,List.length_append,List.length_ofFn,Restrict.bitmap_length]

theorem split_input :
    let xs := input B a idx S D k
    Assn.list 0 (xs ++ List.replicate 0 0) =
      Assn.list 0 (List.ofFn a) * Assn.list m (List.ofFn idx) *
      Assn.list (m+m) (Restrict.bitmap S) * Assn.list (m+m+m) (List.ofFn D) *
      Assn.list (xs.length-3) [k.val] * Assn.list (xs.length-2) [B] *
      Assn.list (xs.length-1) [m] := by
  dsimp only
  rw [input_length,show m+m+m+n+3-3 = m+m+m+n by omega,
    show m+m+m+n+3-2 = m+m+m+n+1 by omega,
    show m+m+m+n+3-1 = m+m+m+n+1+1 by omega]
  simp only [List.replicate_zero,List.append_nil,input,Assn.list_append,zero_add,
    List.length_append,List.length_ofFn,Restrict.bitmap_length,Assn.list_cons,Assn.list_nil,
    mul_one,mul_assoc]

theorem split_output :
    Assn.list 0 (result B a idx S D k) =
      Assn.list 0 (List.ofFn (left B (D k) a idx D)) *
      Assn.list m (List.ofFn (right B (D k) a idx D)) *
      Assn.list (m+m) (Restrict.bitmap S) := by
  simp only [result,Assn.list_append,zero_add,List.length_append,List.length_ofFn]

theorem main_meets {w : ℕ} (hw : (input B a idx S D k).length < 2^w)
    (ha : ∀ i, B+a i < 2^w) (hj : ∀ i, idx i < n+2) :
    Meets w prog 0 (inputSpec (input B a idx S D k) 0 (result B a idx S D k) (80*m+110)) := by
  have hp : prog.procs[0]? = some (main 1) := rfl
  have hlen := input_length B a idx S D k
  have hout := result_length B a idx S D k
  have hd : (List.ofFn D).length = n := List.length_ofFn
  have hc := compute_meets B (D k) a idx D (p := prog) (f := 1) (by omega) ha hj rfl
  sep_enter
  sep_apply split_input B a idx S D k
  iterate 3 sep_step
  subst m_1 bound k_1
  sep_step
  obtain rfl : s = D k := hs.trans (by simp)
  sep_step from ()
  sep_apply (split_output B a idx S D k).symm
  sep_run

theorem runs (hj : ∀ i, idx i < n+2) (ω : ℕ → Bool) :
    let xs := input B a idx S D k
    ∃ t, RunsTo (wordSize 2 xs) prog xs ω (result B a idx S D k) t ∧ t ≤ 80*m+112 := by
  let xs := input B a idx S D k
  let M := xs.foldr max 0
  have hmax : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | he
      · exact le_max_left _ _
      · exact (ih _ he).trans (le_max_right _ _)
  have hb : B ≤ M := hmax xs _ (by simp [xs,input])
  have hp := pow_lt_two_pow_wordSize (by decide : 1 ≤ 2) xs
  have hw : xs.length < 2^wordSize 2 xs := lt_of_le_of_lt (by nlinarith) hp
  have ha (i : Fin m) : B + a i < 2^wordSize 2 xs := by
    have hi : a i ≤ M := hmax xs _ (by simp [xs,input])
    unfold M at hi hb
    exact lt_of_le_of_lt (by nlinarith) hp
  exact runsTo_any_output (main_meets B a idx S D k hw ha hj) hw hw.le
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) ω

end GraphicMI.Ram.PriceColumns
