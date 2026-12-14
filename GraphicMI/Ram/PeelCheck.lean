module

public import GraphicMI.Ram.PeelRange
public import GraphicMI.Ram.PeelSweep

/-! One deterministic pass validating the raw forest numbers followed
by a linear-time forest test on the disjoint union. -/

@[expose] public section
namespace GraphicMI.Ram.Peel
open WordRAM WordRAM.Sep WordRAM.Std Indexed.Validate

wram_def check (rangeP pairP buildP sweepP : ℕ) (n,m,a,s,t,c,out) {
  ok := rangeP(m,a,c)
  if ok == 0 { return 0 }
  z := pairP(n,m,s,t,c,out,out+m)
  z := buildP(m,out,out+(2*m))
  r := sweepP(m,out,out+(2*m))
  if r == 0 { return 1 }
  return 0
}

def code (f : ℕ) := [check (f+1) (f+2) (f+3) (f+4),screen,Indexed.pairNames,build,sweep]

@[simp] theorem code_length (f : ℕ) : (code f).length = 5 := rfl

theorem clean (f : ℕ) : ∀ s ∈ code f, s.NoRand := by
  intro s hs
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

variable {m n a : ℕ} (G : LGraph (Fin n) (Fin m))

theorem allocate (out : ℕ) :
    Assn.free out (space n m a) = Assn.list out (List.replicate m 0) *
      Assn.list (out+m) (List.replicate m 0) * Assn.free (out+2*m) ((a+1)*n+1) := by
  rw [space,Assn.free_add',two_mul,Assn.free_add' out m]; rfl

theorem join (out : ℕ) (c : Fin m → Fin (a+1)) :
    Assn.list out (Indexed.xs G c) * Assn.list (out+m) (Indexed.ys G c) =
      Assn.list out (ends (indexed G c)) := by
  rw [ends,Assn.list_append,List.length_ofFn]
  rfl

theorem accepted_iff {xs : List ℕ} (hx : xs.length = m) (hg : G.Loopless)
    (h : boundedColors a xs xs.length) :
    valid G a xs ↔ (run (indexed G (color a xs hx h)) (3*m)).S.card = 0 :=
  (valid_iff G a xs hx h).trans (verdict (indexed_loopless G _ hg)).symm

set_option maxHeartbeats 3000000 in
theorem check_meets : Checks code := by
  intro p w f n m G a xs hg ha hx hw hp
  have h₀ : p.procs[f]? = some (check (f+1) (f+2) (f+3) (f+4)) := hp.head
  have h₁ : p.procs[f+1]? = some screen := hp 1 (by simp)
  have h₂ : p.procs[f+2]? = some Indexed.pairNames := hp 2 (by simp)
  have h₃ : p.procs[f+3]? = some build := hp 3 (by simp)
  have h₄ : p.procs[f+4]? = some sweep := hp 4 (by simp)
  unfold width at hw
  have hcheck := screen_meets a xs (by omega : 1 < 2^w) h₁
  sep_enter ghost with hs
  unfold space at hs
  sep_step from ()
  sep_step
  · have hbad : ¬ boundedColors a xs xs.length := by
      intro hv
      have := bit_true hv
      omega
    have hres := bit_false (invalid G a xs hx hbad)
    sep_run
    unfold time; omega
  · have hv : boundedColors a xs xs.length := by
      by_contra h
      have := bit_false h
      omega
    let C := color a xs hx hv
    have hB (i : Fin m) : (C i).val*n+n < 2^w := by
      have h := Nat.mul_le_mul_right n (C i).isLt
      rw [Nat.succ_mul] at h
      omega
    have hpair := Indexed.pair_meets G C (by omega : 1 < 2^w) hB h₂
    have hbuild := build_meets _ (indexed_loopless G C hg) (indexed_fits G C)
      h₃ (by omega : m*(2*(m+1))+2*(m+1) < 2^w)
    have hsweep := sweep_meets _ (indexed_loopless G C hg) (indexed_fits G C)
      (Nat.succ_pos _) h₄ (by omega : 3*m+2*((a+1)*n+1)+4 < 2^w)
    have hcolor : Assn.list c xs = Assn.list c (Indexed.colors C) :=
      congrArg (Assn.list c) (as_colors a xs hx hv)
    sep_step
    sep_apply hcolor
    sep_apply allocate out
    sep_step from (List.replicate m 0,List.replicate m 0)
    sep_apply join G out C
    sep_step from ()
    sep_step from ()
    sep_apply hcolor.symm
    sep_run
    · unfold time; omega
    · exact (bit_true ((accepted_iff G hx hg hv).mpr (hr.symm.trans hcond_1))).symm
    · unfold time; omega
    · exact (bit_false (fun h => hcond_1 (hr.trans ((accepted_iff G hx hg hv).mp h)))).symm

end GraphicMI.Ram.Peel
