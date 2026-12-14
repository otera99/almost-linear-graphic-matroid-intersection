module

public import GraphicMI.Ram.RawCheckFields
public import GraphicMI.Ram.ColorCompact
public import GraphicMI.Ram.ArborContract

/-! The input is the original ordinary-intersection instance, followed
by any proposed output. Compute both compact vertex ranges internally. -/

@[expose] public section
namespace GraphicMI.Ram.Raw.Check
open WordRAM WordRAM.Sep WordRAM.Std ArborTrial

wram_def main (guardP sideP compactP : ℕ) (len) {
  m := mem[0]
  if 4+m*9 == len {
    A := mem[3]
    sg := 4+m+m+m+m
    dst := sg+m+m
    q := guardP(m,A,sg,sg+m,dst,dst+m,dst+m+m)
    if q == 1 {
      n := compactP(m,4,len)
      r := compactP(m,4+m+m,len+8*m)
      ptr := len+8*m+8*m
      lim := (m+1)*A+1
      u := sideP(n,m,lim,4,4+m,dst,dst+m+m,ptr)
      v := sideP(r,m,lim,4+m+m,4+m+m+m,dst+m,dst+m+m,ptr+(m*4+(m+m+m+2*n+m*4)))
      mem[0] := u*v
    } else { mem[0] := 0 }
  } else { mem[0] := 0 }
  return 1
}

def prog : Program :=
  ⟨[main 12 13 14,msortRec 4 5 1,columns,scan 7 8 9,mergeRec 6,copy,copySlice,
    ufInit,ufFind,ufUnion 8,SplitCheck.makeRows,score,guard,SplitCheck.side 10 1 2 3 11] ++
    Renumber.code 14⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,Renumber.code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) |
    (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_no_rand

def time (n r m : ℕ) :=
  2*Compact.cost (m+m)+SplitCheck.budget n r m + 150*m + 400
def scratch (n r m : ℕ) :=
  8*m+(8*m+(SplitCheck.extra n m+SplitCheck.extra r m))

variable {n r m w : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A : ℕ) (x y z : Fin m → ℕ)

def words (raw : List ℕ) := inputWords G H a N b A ++ raw
def accepts (raw : List ℕ) :=
  SplitCheck.accepts (graph G) (graph H) A (SplitCheck.codes (.refl _) A a) raw ∧
    ∀ v ∈ raw.take (m+m), v ≤ 2*A

@[simp] theorem words_length (raw : List ℕ) :
    (words G H a N b A raw).length = 4+6*m+raw.length := by simp [words]

theorem accepted :
    accepts G H a A (SplitCheck.fields x y z) ↔
      good a A x y z m ∧
      SplitCheck.matchesScore (graph G) (SplitCheck.support z) x A ∧
      SplitCheck.matchesScore (graph H) (SplitCheck.support z) y A := by
  rw [accepts,SplitCheck.accepts_fields,SplitCheck.valid,← bounded_iff,good]
  tauto

theorem rejected (raw : List ℕ) (h : raw.length ≠ m+m+m) :
    ¬ accepts G H a A raw := by
  rintro ⟨⟨i,j,k,rfl,_⟩,_⟩
  exact h (SplitCheck.fields_length ..)

theorem label_words :
    List.ofFn (ArborTrial.key G) = srcCells G ++ dstCells G := by
  rw [ArborTrial.key,Compact.input_arrays]
  rfl

theorem compact_meets (hw : 2 < 2^w) :
    Meets w prog 14 ((Renumber.spec (ArborTrial.key G) (graph G) w).withCost
      fun _ _ => Compact.cost (m+m)) :=
  Renumber.run_meets _ _ (Program.hasAt_append_right (Program.hasAt_self _)) hw rfl
    (Compact.compacted_graph G (.refl _) Fin.val)

theorem split_input :
    let ys := words G H a N b A (SplitCheck.fields x y z)
    let i := 4+m+m+m+m
    let u := ys.length
    let v := u+8*m+8*m
    Assn.list 0 (ys ++ List.replicate (scratch (vertices G) (vertices H) m) 0) =
      Assn.list 0 [m] * Assn.list 1 [N] * Assn.list 2 [b] * Assn.list 3 [A] *
      Assn.list 4 (List.ofFn (ArborTrial.key G)) *
      Assn.list (4+m+m) (List.ofFn (ArborTrial.key H)) *
      Assn.list i (Perturb.signs (-a)) * Assn.list (i+m) (Perturb.mags (-a)) *
      Assn.list (i+m+m) (List.ofFn x) * Assn.list (i+m+m+m) (List.ofFn y) *
      Assn.list (i+m+m+m+m) (List.ofFn z) *
      Assn.free u (8*m) * Assn.free (u+8*m) (8*m) *
      Assn.list v (List.replicate (SplitCheck.extra (vertices G) m) 0) *
      Assn.list (v+(m*4+(m+m+m+2*vertices G+m*4)))
        (List.replicate (SplitCheck.extra (vertices H) m) 0) := by
  dsimp only
  rw [Assn.list_append,zero_add,scratch]
  simp only [List.replicate_add,Assn.list_append,List.length_replicate,Assn.free]
  rw [label_words,label_words]
  simp only [words,inputWords,cells,SplitCheck.fields,Assn.list_append,List.length_append,
    List.length_cons,List.length_nil,src_length,dst_length,List.length_ofFn,Perturb.signs_length,
    Perturb.mags_length,zero_add,Nat.add_assoc,mul_assoc]
  simp only [Assn.list_cons,Assn.list_nil,mul_one,mul_assoc,
    show (4 : ℕ) = 1+(1+(1+1)) by rfl,Nat.add_assoc,SplitCheck.extra,space]

theorem split_short (raw : List ℕ) :
    let tail := cells G H a ++ raw
    Assn.list 0 (words G H a N b A raw ++ List.replicate (scratch (vertices G) (vertices H) m) 0) =
      Assn.list 0 [m] * Assn.list 1 [N] * Assn.list 2 [b] * Assn.list 3 [A] *
      Assn.list 4 (tail ++ List.replicate (scratch (vertices G) (vertices H) m) 0) := by
  simp only [words,inputWords,List.append_assoc,List.cons_append,List.nil_append,
    Assn.list_cons,Assn.list_nil,mul_one,mul_assoc]

end GraphicMI.Ram.Raw.Check
