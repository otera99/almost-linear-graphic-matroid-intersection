module

public import GraphicMI.Ram.RawInput
public import GraphicMI.Ram.RepeatCore

/-! A raw trial as one step of the actual restart program. The free
tail begins exactly at the address returned by the call. The old input
header remains part of the frame even when the payload is empty. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup Sampling
open scoped ENNReal

variable {n r m W N b A d f t j last : ℕ} {st z : State} {xs : List ℕ}
    {p : Program} {ω : Bits} {s : Stmt} {hf : Heap}

theorem own_input (h : Repeat.Input xs W N d j st) :
    Owned W Heap.empty (Assn.list 0 xs * Assn.free (st.regs 1) (2^W-st.regs 1)) st := by
  have hb := h.base
  have hw := h.words.1 1
  obtain ⟨g,hg,hi,hk⟩ := Assn.exists_list_of_listAt (w := W) h.cells (by omega)
  have hz : ListAt st.mem (st.regs 1) (List.replicate (2^W-st.regs 1) 0) :=
    listAt_replicate.mpr fun i _ => h.fresh _ (by omega)
  obtain ⟨g',hg',hi',hk'⟩ := Assn.exists_list_of_listAt (w := W) hz (by simp; omega)
  have hd : g.Disjoint g' := by
    intro a
    by_contra! ha
    have := (Assn.list_dom hg ha.1).2
    have := (Assn.list_dom hg' ha.2).1
    omega
  exact ⟨_,⟨_,_,0,0,hd,rfl,rfl,hg,hg'⟩,Heap.disjoint_empty_right _,
    by rw [Heap.union_empty]; exact (Heap.in_union hd).mpr ⟨hi,hi'⟩,
    Heap.addrOk_union.mpr ⟨hk,hk'⟩⟩

theorem View.listAt {a : ℕ} (h : View (Assn.list a xs) st) : ListAt st.mem a xs := by
  obtain ⟨_,_,h,hi⟩ := h
  exact Assn.listAt_of_list h hi

theorem tail_zero (h : Repeat.Input xs W N d j st) (hr : Runs W p ω s st .normal z t)
    (hf : View (Assn.free last (2^W-last)) z) : ZeroFrom z.mem last := by
  intro a ha
  by_cases hw : a < 2^W
  · have he := (listAt_replicate.mp hf.listAt) (a-last) (by omega)
    rwa [Nat.add_sub_of_le ha] at he
  have he := hr.withHigh st.mem h.words
  rw [State.withHigh,memMix_self] at he
  have hs := congrArg (fun u => State.mem u a) (hr.det he).2.1
  exact hs.trans ((memMix_of_ge (le_of_not_gt hw)).trans (h.fresh a
    (by have := h.words.1 1; omega)))

variable {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)} {a : Fin m → ℤ}
    {R : Attempt (Certified (Fin m))} {bill : Sampling.Cost} {args : List Expr} {len : Expr}

theorem after_room {x : Addr} {C : Option (Certified (Fin m))}
    (h : Owned W hf (after G H a x W A last C) z) (hw : WordsOk W z)
    (hx : x.base+1 < 2^W) : x.base+1+(PriceLink.buffer A C).length ≤ 2^W := by
  obtain ⟨_,hg,hd,hi,hk⟩ := h
  unfold after at hg
  have hroom := (((WordFact.list (w := W) (x.base+1) (PriceLink.buffer A C)).mul_left _).mul_right _)
      _ _ hg hk _ ((Heap.in_union hd).mp hi).1 hw.2
  by_cases he : PriceLink.buffer A C = []
  · rw [he]
    exact hx.le
  exact hroom.1 he

theorem before_flat (x : Addr) : Flat (before G H a x W) := by
  unfold before input original
  repeat' first | apply Flat.mul | apply Flat.list

set_option maxHeartbeats 1300000 in
theorem Trial.step (ht : Trial G H a p f W N b A d R bill t)
    (hargs : ∀ u : State, WordsOk W u → ListAt u.mem 0 (inputWords G H a N b A) →
      evalArgs W u args = some ((layout m (u.regs 1)).args m N b A))
    (hlen : ∀ u : State, WordsOk W u → ListAt u.mem 0 (inputWords G H a N b A) →
      len.eval W u = some (3*m)) :
    Repeat.Step (inputWords G H a N b A) (fun x => PriceLink.buffer A (some x))
      len W N d (1+3*(trialRounds N b A-1)+6) (t+argsSize args) p (.call 3 f args) R bill := by
  intro j st hj h q ω result hread
  let x := layout m (st.regs 1)
  have hu : j+1 ≤ (N+2)^4 :=
    le_trans (by omega) (Nat.pow_le_pow_right (by omega : 0 < N+2) (by decide : 1 ≤ 4))
  have ho := own_input h
  rw [layout_words _ _ _ _ _ _ (st.regs 1),mul_assoc,mul_comm] at ho
  obtain ⟨_,hpre,join⟩ := ho.split (before_flat x)
  obtain ⟨z,k,last,hr,hk,hpos,hreg,hbase,hend,hfr,hout⟩ :=
    ht 3 hu h.space h.words (hargs _ h.words h.cells) hpre hread
  have hw := (hr.wordsOk h.words).1
  have hx : st.regs 1 < last := hbase
  have hy : z.regs 1 = st.regs 1 := by simp [hreg]
  have hv := view hout
  have hflag : z.mem (z.regs 1) = PriceLink.status result := by
    rw [hy]
    exact hv.parts.1.parts.1.parts.2.get
  have hh : View (Assn.list 0 (inputWords G H a N b A)) z := by
    rw [layout_words _ _ _ _ _ _ (st.regs 1)]
    have hb := join hout
    unfold after at hb
    rw [mul_comm,← mul_assoc,← mul_assoc,← mul_assoc] at hb
    exact (view hb).parts.1.parts.1.parts.1
  have hc := hh.listAt
  refine ⟨z,k,last,hr,by rwa [add_comm] at hk,hpos,hreg,hx.le,hend,?_,hc,
    tail_zero h hr hv.parts.2,?_⟩
  · rwa [PriceLink.finalSlot,show j+1+3*(trialRounds N b A-1)+6 =
        j+(1+3*(trialRounds N b A-1)+6) by omega] at hfr
  cases result with
  | none => exact hflag
  | some C =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [hflag]
      exact one_ne_zero
    · rw [hy]
      exact hv.parts.1.parts.2.listAt
    · rw [buffer_length]
      exact hlen _ hw hc
    · rw [buffer_length,inputWords_length]
      omega
    · rw [hy]
      exact after_room hout hw (show st.regs 1+1 < 2^W by omega)
    · rw [hy]
      omega

end GraphicMI.Ram.Raw
