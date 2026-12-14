module

public import GraphicMI.Ram.ArborCheckData
public import GraphicMI.Ram.ArborCheckWidth
public import GraphicMI.Ram.PeelCheck
public import GraphicMI.Ram.TrimSize

/-! One deterministic program checks the length, reads the proposed
arboricity, computes the address range, and checks both certificates.
Only the graph and its edge count are trusted. -/

@[expose] public section
namespace GraphicMI.Ram.ArborCheck
open WordRAM WordRAM.Sep WordRAM.Std Indexed.Validate

wram_def main (scan peel dense : ℕ) (len) {
  m := mem[0]
  if 1+m+m+1+m+m+m == len {
    a := mem[1+m+m]
    if m < a {
      mem[0] := 0
      return 1
    }
    n := scan(m,1)
    q := peel(n,m,a,1,1+m,1+m+m+1,len+n)
    r := dense(m,a,1,1+m+m+1+m,len)
    mem[0] := q*r
  } else {
    mem[0] := 0
  }
  return 1
}

def prog : Program :=
  ⟨[main 1 2 7,Trim.count] ++ (Peel.code 2 ++ Bitmap.code 7)⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  rcases List.mem_append.mp hs with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> wram_no_rand
  · exact (List.mem_append.mp h).elim (Peel.clean _ s) (Bitmap.clean _ s)

theorem peel_at : prog.HasAt 2 (Peel.code 2) :=
  Program.hasAt_append_mid [main 1 2 7,Trim.count] (Peel.code 2) (Bitmap.code 7)

theorem dense_at : prog.HasAt 7 (Bitmap.code 7) :=
  Program.hasAt_append_right (l₁ := [main 1 2 7,Trim.count])
    (Program.hasAt_append_right (l₁ := Peel.code 2) (Program.hasAt_self (Bitmap.code 7)))

variable {m n a : ℕ} (G : LGraph (Fin n) (Fin m)) (raw xs ys : List ℕ)

def cost (m : ℕ) := 1300*(m+1)

theorem split_short :
    Assn.list 0 (input G raw ++ List.replicate (extra (Trim.size G) m) 0) =
      Assn.list 0 [m] * Assn.list 1 (srcCells G ++ dstCells G ++ raw ++
        List.replicate (extra (Trim.size G) m) 0) := by
  simp only [input,List.append_assoc,Assn.list_append]
  rfl

theorem split_full (hx : xs.length = m) :
    let raw := a :: (xs ++ ys)
    let len := (input G raw).length
    Assn.list 0 (input G raw ++ List.replicate (extra (Trim.size G) m) 0) =
      Assn.list 0 [m] * Assn.list 1 (srcCells G) * Assn.list (1+m) (dstCells G) *
      Assn.list (1+m+m) [a] * Assn.list (1+m+m+1) xs * Assn.list (1+m+m+1+m) ys *
      Assn.free len (Trim.size G) * Assn.free (len+Trim.size G) (Peel.space (Trim.size G) m m) := by
  dsimp only
  rw [Assn.list_append,zero_add,mul_assoc _ (Assn.free _ _),← Assn.free_add']
  congr 1
  rw [input,Assn.list_append,Assn.list_append,Assn.list_append,zero_add,zero_add,zero_add]
  simp only [List.length_append,List.length_cons,List.length_nil,src_length,dst_length,
    Assn.list_cons,Assn.list_nil,mul_one,Assn.list_append,hx,mul_assoc]

theorem carve (s n : ℕ) (ha : a ≤ m) :
    Assn.free s (Peel.space n m m) =
      Assn.free s (Peel.space n m a) *
      Assn.free (s+Peel.space n m a) (Peel.space n m m - Peel.space n m a) := by
  have h : Peel.space n m a ≤ Peel.space n m m := by
    unfold Peel.space
    gcongr
  rw [← Assn.free_add',Nat.add_sub_of_le h]

theorem short {w : ℕ} (hw : 1+m+m+1+m+m+m < 2^w) (h : raw.length ≠ m+m+m+1) :
    Meets w prog 0 (inputSpec (input G raw) (extra (Trim.size G) m)
      [bit (ArborEntry.Answer G raw)] (cost m)) := by
  rw [bit_false (fun h' : ArborEntry.Answer G raw => h h'.length)]
  have hp : prog.procs[0]? = some (main 1 2 7) := rfl
  have hl := input_length G raw
  sep_enter
  sep_apply split_short G raw
  sep_step
  subst m_1
  sep_step
  sep_run
  unfold cost; omega

set_option maxHeartbeats 2200000 in
theorem full (hg : G.Loopless) (hx : xs.length = m) (hy : ys.length = m+m)
    {w : ℕ} (hw : 1+m+m+1+m+m+m < 2^w)
    (hs : (input G (a :: (xs ++ ys))).length + extra (Trim.size G) m < 2^w)
    (hpw : Peel.width (Trim.size G) m m < 2^w) (hbw : 2*m*m+2 < 2^w) :
    Meets w prog 0 (inputSpec (input G (a :: (xs ++ ys))) (extra (Trim.size G) m)
      [bit (ArborEntry.Answer G (a :: (xs ++ ys)))] (cost m)) := by
  have hp : prog.procs[0]? = some (main 1 2 7) := rfl
  have hl : (input G (a :: (xs ++ ys))).length = 1+m+m+1+m+m+m := by
    rw [input_length,List.length_cons,List.length_append,hx,hy]; omega
  unfold extra at hs
  have ht := Trim.size_meets G (p := prog) (f := 1) (w := w)
    (by omega) (by omega) rfl
  sep_enter
  sep_apply split_full G xs ys (a := a) hx
  sep_step
  subst m_1
  sep_step
  · sep_step
    sep_step
    subst a_1
    sep_step
    sep_step
    · have hbad := bit_false (fun h : ArborEntry.Answer G (a :: (xs ++ ys)) =>
        Nat.not_le.mpr hcond_1 ((split_answer G xs ys hg hx hy).mp h).1)
      sep_run
      unfold cost; omega
    · have ha : a ≤ m := by omega
      have ht' : Peel.width (Trim.size G) m a < 2^w := by
        apply lt_of_le_of_lt _ hpw
        unfold Peel.width
        gcongr
      have ho : Peel.space (Trim.size G) m a ≤ Peel.space (Trim.size G) m m := by
        unfold Peel.space
        gcongr
      have hp' := Peel.check_meets (Trim.graph G) a xs (Trim.loopless G hg) ha hx ht' peel_at
      have hd := Bitmap.check_meets (Trim.graph G) ys hy (w := w) dense_at
      have hv := result G xs ys hg ha hx hy
      have hval : bit (ArborEntry.Answer G (a :: (xs ++ ys))) ≤ 1 := by
        unfold bit; split <;> decide
      rw [hv] at hval
      sep_step
      sep_step
      sep_step from ()
      sep_apply carve ((input G (a :: (xs ++ ys))).length + Trim.size G) (Trim.size G) ha
      sep_step
      sep_step from ()
      sep_step
      sep_step from ()
      sep_run
      unfold cost Peel.time Bitmap.time; omega

end GraphicMI.Ram.ArborCheck
