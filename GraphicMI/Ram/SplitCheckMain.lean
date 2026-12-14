module

public import GraphicMI.Ram.SplitCheckFields

/-! A single deterministic verifier for a raw certificate. -/

@[expose] public section

namespace GraphicMI.Ram.SplitCheck
open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (checkP sideP : ℕ) (len) {
  m := mem[2]
  if 4+m*8 == len {
    n := mem[0]
    r := mem[1]
    bound := mem[3]
    a := 4+m+m+m+m
    q := checkP(m,bound,a,a+m,a+m+m,a+m+m+m)
    if q == 1 {
      lim := (m+1)*bound+1
      s := sideP(n,m,lim,4,4+m,a+m,a+m+m+m,len)
      u := sideP(r,m,lim,4+m+m,4+m+m+m,a+m+m,a+m+m+m,len+(m*4+(m+m+m+2*n+m*4)))
      mem[0] := s*u
    } else { mem[0] := 0 }
  } else { mem[0] := 0 }
  return 1
}

def prog : Program :=
  ⟨[main 12 13,msortRec 4 5 1,columns,scan 7 8 9,mergeRec 6,copy,copySlice,
    ufInit,ufFind,ufUnion 8,makeRows,score,check,side 10 1 2 3 11]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> wram_no_rand

def budget (n r m : ℕ) := cost n m + cost r m + 55*m+300

variable {n r m M : ℕ} (L : LGraph (Fin n) (Fin m)) (R : LGraph (Fin r) (Fin m))
  (B : ℕ) (a x y b : Fin m → ℕ)

def input (raw : List ℕ) := [n,r,m,B] ++ srcCells L ++ dstCells L ++
  srcCells R ++ dstCells R ++ List.ofFn a ++ raw

@[simp] theorem input_length (raw : List ℕ) :
    (input L R B a raw).length = 4 + 5*m + raw.length := by
  simp only [input,List.length_append,List.length_cons,List.length_nil,
    src_length,dst_length,List.length_ofFn]
  omega

theorem split_input :
    let xs := input L R B a (fields x y b)
    let i := 4+m+m+m+m
    Assn.list 0 (xs ++ List.replicate (extra n m + extra r m) 0) =
      Assn.list 0 [n] * Assn.list 1 [r] * Assn.list 2 [m] * Assn.list 3 [B] *
      Assn.list 4 (srcCells L) * Assn.list (4+m) (dstCells L) *
      Assn.list (4+m+m) (srcCells R) * Assn.list (4+m+m+m) (dstCells R) *
      Assn.list i (List.ofFn a) * Assn.list (i+m) (List.ofFn x) *
      Assn.list (i+m+m) (List.ofFn y) * Assn.list (i+m+m+m) (List.ofFn b) *
      Assn.list xs.length (List.replicate (extra n m) 0) *
      Assn.list (xs.length+(m*4+(m+m+m+2*n+m*4))) (List.replicate (extra r m) 0) := by
  dsimp only
  rw [Assn.list_append,zero_add,List.replicate_add,Assn.list_append,List.length_replicate]
  simp only [input,fields,Assn.list_append,List.length_append,List.length_cons,List.length_nil,
    src_length,dst_length,List.length_ofFn,zero_add,Nat.add_assoc,mul_assoc]
  simp only [Assn.list_cons,Assn.list_nil,mul_one,mul_assoc,
    show (4 : ℕ) = 1+(1+(1+1)) by rfl,Nat.add_assoc,extra,space]

theorem split_short (raw : List ℕ) :
    let tail := srcCells L ++ dstCells L ++ srcCells R ++ dstCells R ++ List.ofFn a ++ raw
    Assn.list 0 (input L R B a raw ++ List.replicate (extra n m + extra r m) 0) =
      Assn.list 0 [n] * Assn.list 1 [r] * Assn.list 2 [m] * Assn.list 3 [B] *
      Assn.list 4 (tail ++ List.replicate (extra n m + extra r m) 0) := by
  simp only [input,List.append_assoc,List.cons_append,List.nil_append,
    Assn.list_cons,Assn.list_nil,mul_one,mul_assoc]

theorem invalid_meets {w : ℕ} (hw : 4+m*8 < 2^w) (hw' : 8 < 2^w)
    (raw : List ℕ) (h : raw.length ≠ m+m+m) :
    Meets w prog 0 (inputSpec (input L R B a raw) (extra n m + extra r m)
      [bit (accepts L R B a raw)] (budget n r m)) := by
  have he : ¬accepts L R B a raw := by
    rintro ⟨x,y,b,rfl,_⟩
    exact h (fields_length ..)
  rw [bit_no he]
  have hp : prog.procs[0]? = some (main 12 13) := rfl
  have hlen := input_length L R B a raw
  sep_enter
  sep_apply split_short L R B a raw
  sep_step
  subst m_1
  sep_step
  sep_run
  unfold budget
  omega

theorem bit_mul {P Q : Prop} : bit P * bit Q = bit (P ∧ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [bit,hp,hq]

set_option maxHeartbeats 2800000 in
theorem fields_meets {w : ℕ} (hw : 8 < 2^w)
    (hs : (input L R B a (fields x y b)).length + (extra n m + extra r m) < 2^w)
    (hl : limit m M < 2^w) (hm : M+M < 2^w) (hB : B ≤ M)
    (ha : ∀ i, a i ≤ M) (hx : ∀ i, x i ≤ M) (hy : ∀ i, y i ≤ M) :
    Meets w prog 0 (inputSpec (input L R B a (fields x y b)) (extra n m + extra r m)
      [bit (accepts L R B a (fields x y b))] (budget n r m)) := by
  simp only [accepts_fields]
  have hp : prog.procs[0]? = some (main 12 13) := rfl
  have hlen := input_length L R B a (fields x y b)
  rw [fields_length] at hlen
  have hplaced : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → prog.procs[i]? = kruskal.procs[i]? := by
    intro i hi hj
    interval_cases i <;> rfl
  have hcheck := check_meets B a x y b (p := prog) (f := 12) (by omega) hm hB ha hx hy rfl
  have hcap : (m+1)*B+1 < 2^w := by
    have he := (cap_le (m := m) B hB).trans (Nat.le_mul_of_pos_left _ (show 0 < m+1 by omega))
    unfold limit at hl
    exact he.trans_lt (by omega)
  sep_enter aux
  sep_apply split_input L R B a x y b
  sep_step
  subst m_1
  sep_step
  · iterate 9 sep_step
    subst n_1 r_1 bound
    sep_step from ()
    subst q
    sep_step
    · have hok := bit_eq.mp hcond_1
      have hb := support_eq B a x y b hok
      sep_apply congrArg (Assn.list (4+m+m+m+m+m+m+m)) hb
      have hleft := side_meets L (support b) x B (p := prog) (f := 13)
        (by omega) hl hB hx rfl hplaced rfl rfl
      iterate 3 sep_step
      sep_step from ()
      clear hleft
      have hright := side_meets R (support b) y B (p := prog) (f := 13)
        (by omega) hl hB hy rfl hplaced rfl rfl
      have hs' : (input L R B a (fields x y b)).length+(m*4+(m+m+m+2*n+m*4))+
          extra r m < 2^w := by rw [Nat.add_assoc]; exact hs
      sep_step
      sep_step from ()
      have hres : bit (valid L R B a x y b) =
          bit (matchesScore L (support b) x B) * bit (matchesScore R (support b) y B) := by
        simp only [valid,hok,true_and,bit_mul]
      have hbit := bit_le (valid L R B a x y b)
      rw [hres] at hbit
      sep_run
      unfold budget
      omega
    · have he := bit_no (show ¬valid L R B a x y b from fun hv => hcond_1 (bit_yes hv.1))
      sep_run
      unfold budget
      omega

end GraphicMI.Ram.SplitCheck
