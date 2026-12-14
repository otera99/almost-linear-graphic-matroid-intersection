module

public import GraphicMI.Ram.RawCheckLayout

/-! Linking the arithmetic scan, two coordinate compressions and
the two Kruskal computations in a single deterministic checker. -/

@[expose] public section
namespace GraphicMI.Ram.Raw.Check
open WordRAM WordRAM.Sep WordRAM.Std ArborTrial
open SplitCheck (bit bit_no bit_le bit_eq bit_yes)

variable {n r m w : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A : ℕ)

theorem invalid_meets (hw : 9 < 2^w) (ht : 4+9*m < 2^w)
    (raw : List ℕ) (h : raw.length ≠ m+m+m) :
    Meets w prog 0 (inputSpec (words G H a N b A raw) (scratch (vertices G) (vertices H) m)
      [bit (accepts G H a A raw)] (time (vertices G) (vertices H) m)) := by
  have hp : prog.procs[0]? = some (main 12 13 14) := rfl
  rw [bit_no (rejected G H a A raw h)]
  have hlen := words_length G H a N b A raw
  sep_enter
  sep_apply split_short G H a N b A raw
  sep_step
  subst m_1
  sep_step
  sep_run
  unfold time
  omega

theorem side_meets {l : ℕ} (L : LGraph (Fin l) (Fin m)) (x z : Fin m → ℕ)
    (hw : 4 < 2^w) (hl : SplitCheck.limit m (2*A) < 2^w) (hx : ∀ i, x i ≤ 2*A) :
    Meets w prog 13
      ((SplitCheck.sideSpec L (SplitCheck.support z) x A w).withCost fun _ _ =>
        SplitCheck.cost l m) := by
  have hplaced : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → prog.procs[i]? = kruskal.procs[i]? := by
    intro i hi hj
    interval_cases i <;> rfl
  exact SplitCheck.side_meets L _ _ _ hw hl (by omega) hx rfl hplaced rfl rfl

set_option maxHeartbeats 4000000 in
theorem checked_meets (x y z : Fin m → ℕ) (ha : ∀ i, (a i).natAbs ≤ A)
    (hw : 9 < 2^w) (hA : 4*A+1 < 2^w)
    (hs : (words G H a N b A (SplitCheck.fields x y z)).length +
      scratch (vertices G) (vertices H) m < 2^w)
    (hl : SplitCheck.limit m (2*A) < 2^w) :
    Meets w prog 0 (inputSpec (words G H a N b A (SplitCheck.fields x y z))
      (scratch (vertices G) (vertices H) m)
      [bit (accepts G H a A (SplitCheck.fields x y z))] (time (vertices G) (vertices H) m)) := by
  have hp : prog.procs[0]? = some (main 12 13 14) := rfl
  have hlen := words_length G H a N b A (SplitCheck.fields x y z)
  rw [SplitCheck.fields_length] at hlen
  have hc := guard_meets a A x y z ha hA (p := prog) (f := 12) rfl
  have hcap : (m+1)*A+1 < 2^w := by
    have he := (SplitCheck.cap_le (m := m) A (by omega : A ≤ 2*A)).trans
      (Nat.le_mul_of_pos_left _ (show 0 < m+1 by omega))
    unfold SplitCheck.limit at hl
    exact he.trans_lt (by omega)
  unfold scratch at hs
  have hs₁ := hs
  unfold SplitCheck.extra space at hs₁
  have hs₂ : (words G H a N b A (SplitCheck.fields x y z)).length + 8*m + 8*m +
      (m*4+(m+m+m+2*vertices G+m*4)) + SplitCheck.extra (vertices H) m < 2^w := by
    unfold SplitCheck.extra space
    omega
  sep_enter aux
  sep_apply split_input G H a N b A x y z
  sep_step
  subst m_1
  sep_step
  · iterate 7 sep_step
    subst A_1
    sep_step from ()
    subst q
    sep_step
    · have hok := bit_eq.mp hcond_1
      have hb := SplitCheck.support_eq A _ x y z hok.1
      sep_apply congrArg (Assn.list (4+m+m+m+m+m+m+m+m)) hb
      have hc₁ := compact_meets G (by omega : 2 < 2^w)
      sep_step
      sep_step from ()
      clear hc₁
      have hc₂ := compact_meets H (by omega : 2 < 2^w)
      sep_step
      sep_step from ()
      have hleft := side_meets A (graph G) x z (by omega) hl (fun i => (hok.2 i i.isLt).1)
      iterate 5 sep_step
      subst ptr
      sep_step from ()
      clear hleft
      have hright := side_meets A (graph H) y z (by omega) hl (fun i => (hok.2 i i.isLt).2)
      sep_step
      sep_step from ()
      have hres : bit (accepts G H a A (SplitCheck.fields x y z)) =
          bit (SplitCheck.matchesScore (graph G) (SplitCheck.support z) x A) *
          bit (SplitCheck.matchesScore (graph H) (SplitCheck.support z) y A) := by
        simp only [accepted,hok,true_and,SplitCheck.bit_mul]
      have hbit := bit_le (accepts G H a A (SplitCheck.fields x y z))
      rw [hres] at hbit
      subst u v
      sep_run
      unfold time SplitCheck.budget
      omega
    · have he := bit_no (show ¬ accepts G H a A (SplitCheck.fields x y z)
        from fun h => hcond_1 (bit_yes ((accepted G H a A x y z).mp h).1))
      sep_run
      unfold time
      omega

end GraphicMI.Ram.Raw.Check
