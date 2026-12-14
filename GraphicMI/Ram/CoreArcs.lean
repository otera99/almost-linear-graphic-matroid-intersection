module

public import GraphicMI.Ram.PlainArcs

/-! The first two sections of a gate network consist of the output
arcs and the capacity arcs of the gates. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow GateOrder

def coreRows (m o g d off : ℕ) (rev : Bool) :=
  (List.ofFn (fun i : Fin o => directed off rev (outputBase m+i) 0 d) ++
   List.ofFn (fun i : Fin g => directed off rev (gateBase m o+i) (upperBase m o g+i) d))

@[simp] theorem length_coreRows (m o g d off : ℕ) (rev : Bool) :
    (coreRows m o g d off rev).length = o+g := by simp [coreRows]

theorem core_false (m o g d off : ℕ) :
    coreRows m o g d off false =
      List.ofFn (plainRow o (off+1+m) 1 off 0 d) ++
      List.ofFn (plainRow g (off+1+m+o) 1 (off+1+m+o+g) 1 d) := by
  unfold plainRow
  simp [coreRows,directed,outputBase,gateBase,upperBase,Nat.add_assoc]

theorem core_true (m o g d off : ℕ) :
    coreRows m o g d off true =
      List.ofFn (plainRow o off 0 (off+1+m) 1 d) ++
      List.ofFn (plainRow g (off+1+m+o+g) 1 (off+1+m+o) 1 d) := by
  unfold plainRow
  simp [coreRows,directed,outputBase,gateBase,upperBase,Nat.add_assoc]

theorem join_arcs (dst : ℕ) (xs ys : List Edge) :
    Assn.list dst (arcListWords xs) * Assn.list (dst+xs.length*15) (arcListWords ys) =
      Assn.list dst (arcListWords (xs ++ ys)) := by
  rw [arcListWords_append,Assn.list_append,arcListWords_length]

theorem split_arcs (dst m n : ℕ) :
    Assn.free dst ((m+n)*15) = Assn.free dst (m*15) * Assn.free (dst+m*15) (n*15) := by
  rw [Nat.add_mul,Assn.free_add']

wram_def coreArcs (plain : ℕ) (dst,off,rev,m,o,g,d) {
  a := off+1+m
  b := a+o
  k := b+g
  if rev {
    dst := plain(dst,o,off,0,a,1,d)
    dst := plain(dst,g,k,1,b,1,d)
  } else {
    dst := plain(dst,o,a,1,off,0,d)
    dst := plain(dst,g,b,1,k,1,d)
  }
  return dst
}

def coreSpec (w : ℕ) : Spec (Bool × ℕ × ℕ) where
  pre := fun (rev,o,g) args => ⨆ (dst : ℕ) (off : ℕ) (m : ℕ) (d : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,d] ∧ dst+(o+g)*15 < 2^w ∧
      off+1+m+o+g+g < 2^w⌝ * Assn.free dst ((o+g)*15)
  post := fun (rev,o,g) args r => ⨆ (dst : ℕ) (off : ℕ) (m : ℕ) (d : ℕ),
    ⌜args = [dst,off,rev.toNat,m,o,g,d] ∧ r = dst+(o+g)*15⌝ *
      Assn.list dst (arcListWords (coreRows m o g d off rev))

set_option maxHeartbeats 600000 in
theorem coreArcs_meets {p : Program} {w f plain wr : ℕ}
    (hp : p.procs[f]? = some (coreArcs plain))
    (ha : p.procs[plain]? = some (plainArcs wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((coreSpec w).withCost fun t _ => 90*(t.2.1+t.2.2)+120) := by
  have hplain := plainArcs_meets (w := w) ha hr
  sep_enter ⟨rev,o,g⟩ with hd hw
  sep_apply split_arcs dst o g
  iterate 3 sep_step
  subst_vars
  cases rev
  · simp only [Bool.toNat_false]
    sep_step
    sep_step
    sep_step from o
    sep_step from g
    have hj := join_arcs dst (List.ofFn (plainRow o (off+1+m) 1 off 0 d))
      (List.ofFn (plainRow g (off+1+m+o) 1 (off+1+m+o+g) 1 d))
    rw [List.length_ofFn,← core_false] at hj
    sep_apply hj
    sep_run
  · simp only [Bool.toNat_true]
    sep_step
    sep_step
    sep_step from o
    sep_step from g
    have hj := join_arcs dst (List.ofFn (plainRow o off 0 (off+1+m) 1 d))
      (List.ofFn (plainRow g (off+1+m+o+g) 1 (off+1+m+o) 1 d))
    rw [List.length_ofFn,← core_true] at hj
    sep_apply hj
    sep_run

end GraphicMI.Ram
