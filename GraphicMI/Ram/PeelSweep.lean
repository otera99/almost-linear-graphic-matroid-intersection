module

public import GraphicMI.Ram.PeelBuild

/-! The fixed-length walk leaves the number of unremoved edges in the
return register. A zero count accepts the proposed partition. -/

@[expose] public section
namespace GraphicMI.Ram.Peel
open WordRAM WordRAM.Sep WordRAM.Std

wram_def sweep (m,a,t) {
  x := 0
  j := 0
  r := m
  for i in 0 .. 3*m {
    d := mem[t+x]
    if d / (m+1) == 1 {
      e := d - (m+1)
      u := mem[a+e]
      v := mem[a+m+e]
      y := u+v-x
      b := mem[t+y]
      mem[t+x] := 0
      mem[t+y] := b-d
      x := y
      r := r-1
    } else {
      if j < 2*m {
        x := mem[a+j]
        j := j+1
      }
    }
  }
  return r
}

variable {m n w f : ℕ} {p : Program} (G : LGraph ℕ (Fin m))

noncomputable def sweepSpec (n : ℕ) : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (t : ℕ), ⌜args = [m,a,t]⌝ *
    Assn.list a (ends G) * Assn.list t (counters G Finset.univ n)
  post _ args r := ⨆ (a : ℕ) (t : ℕ), ⌜args = [m,a,t] ∧ r = (run G (3*m)).S.card⌝ *
    Assn.list a (ends G) * Assn.list t (counters G (run G (3*m)).S n)

set_option maxHeartbeats 3000000 in
theorem sweep_meets (hg : G.Loopless) (hfit : Fits G n) (hn : 0 < n)
    (hp : p.procs[f]? = some sweep) (hw : 3*m+2*n+4 < 2^w) :
    Meets w p f ((sweepSpec G n).withCost fun _ _ => 400*m+60) := by
  have hl := ends_length G
  have hstart : (run G 0).S.card = m := by simp [start]
  sep_enter ghost
  iterate 3 sep_step
  sep_for (fun i (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let s := run G i
    ⟨[m,a,t,s.x,s.j,s.S.card,i,q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2],
      i ≤ 3*m,110*(3*m-i)+5,[Assn.list a (ends G),Assn.list t (counters G s.S n)]⟩)
    with ⟨d₀,e₀,u₀,v₀,y₀,b₀⟩
  · let s := run G i
    have hx := cursor G hfit hn i
    have hc := load_length G (run G i).S n
    sep_step
    rw [read] at hd
    subst d
    sep_step
    · have h : leaf G s.S s.x := by unfold leaf s; omega
      let z := edge G h
      have hd : mass G s.S s.x - (m+1) = z.val := by
        rw [(edge_spec G h).2.2,value,Nat.add_sub_cancel_left]
      have hn' := near G hfit h
      have he := (edge_spec G h).2.1
      have hu := hfit z
      have hstep : run G (i+1) = pop G s h := by rw [run_succ,step,dite_eq_left h]
      have hsize : (run G (i+1)).S.card = s.S.card-1 := by
        rw [hstep]; exact Finset.card_erase_of_mem he
      sep_step
      rw [hd] at he_1
      subst e
      iterate 2 sep_step
      rw [src] at hu_1
      rw [dst] at hv
      subst u v
      sep_step
      have hother : y = other G h := hy
      rw [hother] at *
      sep_step
      rw [read] at hb
      subst b
      sep_run
      · rw [hstep]
        exact load_erase G _ hg h n
      · rw [hstep]; exact hx_1
      · rw [hstep]; rfl
      · exact hsize.symm
    · have h : ¬leaf G s.S s.x := by unfold leaf s; omega
      have hstep : run G (i+1) = advance G s := by rw [run_succ,step,dite_eq_right h]
      sep_step
      · have hj : s.j < 2*m := by unfold s; omega
        rw [advance,ite_eq_left hj] at hstep
        sep_run
        · rw [hstep]
        · rw [hstep]
          exact hx_1.trans (List.getD_eq_getElem _ _ (by omega : (run G i).j < (ends G).length)).symm
        · rw [hstep]
        · rw [hstep]
      · have hj : ¬ s.j < 2*m := by unfold s; omega
        rw [advance,ite_eq_right hj] at hstep
        sep_run
        all_goals rw [hstep]
  · sep_run

end GraphicMI.Ram.Peel
