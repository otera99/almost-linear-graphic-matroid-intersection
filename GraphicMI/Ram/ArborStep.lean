module

public import GraphicMI.Ram.ArborEntry

/-! A successful search publishes one word for the optimum, one color
per edge and one vertex-membership bit per endpoint occurrence. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Arbor
open scoped ENNReal

variable {n m W N b R f t last : ℕ} {G : LGraph (Fin n) (Fin m)}
    {st z : State} {p : Program} {hf : Heap}
    {Rnd : Attempt (Boundary G)} {bill : Sampling.Cost}

theorem after_room {x : PackTrial.Addr} {Z : Option (Boundary G)}
    (h : Owned W hf (ArborTrial.after G x W Z last) z) (hw : WordsOk W z) :
    x.base+1+(ArborTrial.data Z).length ≤ 2^W := by
  obtain ⟨_,hg,hd,hi,hk⟩ := h
  unfold ArborTrial.after at hg
  have hr := (((WordFact.list (w := W) (x.base+1) (ArborTrial.data Z)).mul_left _).mul_right _)
      _ _ hg hk _ ((Heap.in_union hd).mp hi).1 hw.2
  exact hr.1 (List.ne_nil_of_length_pos (by rw [ArborTrial.data_length]; omega))

theorem before_flat (x : PackTrial.Addr) : Flat (PackTrial.before G (fun _ => 1) x W) := by
  unfold PackTrial.before PackTrial.input
  repeat' first | apply Flat.mul | apply Flat.list

set_option maxHeartbeats 1300000 in
theorem step (ht : ArborTrial.Trial G p f W N b R Rnd bill t) (hs : 4+4*m < 2^W) :
    Repeat.Step (words G N b) ArborTrial.output len W N R (ArborTrial.stride m) (t+argsSize args)
      p (.call 3 f args) Rnd bill := by
  intro j st hj h q ω result hread
  let x := layout m (st.regs 1)
  have ho := Raw.own_input h
  rw [layout_words _ _ _ (st.regs 1),mul_assoc,mul_comm] at ho
  obtain ⟨_,hpre,join⟩ := ho.split (before_flat x)
  obtain ⟨z,k,last,hr,hk,hpos,hreg,hbase,hend,hfr,hout⟩ :=
    ht 3 hj h.space h.words (eval hs h.cells).1 hpre hread
  have hw := (hr.wordsOk h.words).1
  have hx : st.regs 1 < last := hbase
  have hy : z.regs 1 = st.regs 1 := by simp [hreg]
  have hv := Raw.view hout
  have hflag : z.mem (z.regs 1) = Child.status result := by
    rw [hy]
    exact hv.parts.1.parts.1.parts.2.get
  have hh : Raw.View (Assn.list 0 (words G N b)) z := by
    rw [layout_words _ _ _ (st.regs 1)]
    have hb := join hout
    unfold ArborTrial.after at hb
    rw [mul_comm,← mul_assoc,← mul_assoc,← mul_assoc] at hb
    exact (Raw.view hb).parts.1.parts.1.parts.1
  have hc := hh.listAt
  refine ⟨z,k,last,hr,by rwa [add_comm] at hk,hpos,hreg,hx.le,hend,hfr,hc,
    Raw.tail_zero h hr hv.parts.2,?_⟩
  cases result with
  | none => exact hflag
  | some B =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [hflag]
      exact one_ne_zero
    · rw [hy]
      exact hv.parts.1.parts.2.listAt
    · rw [ArborTrial.output_length]
      exact (eval hs hc).2
    · rw [ArborTrial.output_length,words_length]
      omega
    · rw [hy]
      exact after_room hout hw
    · rw [hy]
      omega

end GraphicMI.Ram.ArborEntry
