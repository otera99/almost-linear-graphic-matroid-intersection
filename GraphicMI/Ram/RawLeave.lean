module

public import GraphicMI.Ram.RawEnter

/-! Exit from a sampled trial, preserving the next free address and
the six public input columns on either branch of the flag guard. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup Normalize

variable {n r m N b A W f last : ℕ} {p : Program} {hf : Heap} {st z : State}

theorem Regs.keep {x : Addr} {c y : ℕ} (h : Regs m c N b A x st)
    (hy : z.regs = Function.update st.regs 12 y) : Regs m c N b A x z := by
  obtain ⟨hm,hs,ht,hsg,hsz,hb,hN,hA,hc⟩ := h
  constructor <;> rw [hy] <;> assumption

variable (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)
  (X : Src G (live G H) N) (Y : Src H (live G H) N) (τ : AlgorithmTape (Fin (live G H).card) N b A)
  (C : Option (Certified (Fin (live G H).card)))

set_option maxHeartbeats 1600000 in
theorem leave (ω : Bits) (hp : p.HasAt f (commitCode f))
    (ha : ∀ i, (a i).natAbs ≤ A) (hw : 36 < 2^W) (hb : 2*A < 2^W)
    (hlim : trialRounds N b A < 2^W)
    (hstart : (x.call m (live G H).card N b A).start < 2^W)
    (hword : WordsOk W st) (hr : Regs m (live G H).card N b A x st)
    (hmem : Owned W hf (received G H a x X Y τ C W last) st) :
    ∃ z k, Runs W p ω (.call 13 f Arg.finish) st .normal z k ∧
      z.pos = st.pos ∧ z.regs 12 = st.regs 12 ∧ k ≤ 150*m+661 ∧ x.base < last ∧
      Owned W hf (after G H a x W A last (C.map (restore G H a))) z := by
  have hbase : x.base+1 < 2^W := by rw [Addr.next] at hstart; omega
  have hh := read_header ((view hmem).parts.2.parts.1)
  have hi := (evaluate hr hh hw hlim hstart).2
  rw [regroup] at hmem
  have h := discard hmem (closing_flat G H a x C)
  have hpre : Owned W hf ((commitSpec G H a x C N b A W last).pre ()
      (finalArgs m (live G H).card N b A x)) st :=
    h.mono (by intro g c hg; exact Assn.pure_mul_apply.mpr ⟨⟨rfl,hbase⟩,hg⟩)
  obtain ⟨y,k,v,hc,hpos,hreg,ht,hpost⟩ := Owned.call_at 13 ω hp (commit_det _)
    (commit_meets G H a x C ha (by omega) hb (Padded.placed _ _)) hword hi hpre (commit_flat G H a x C _)
  have hout : Owned W hf (after G H a x W A last (C.map (restore G H a))) y :=
    hpost.mono (by intro g c hg; exact (Assn.pure_mul_apply.mp hg).2)
  refine ⟨y,k,hc,hpos,?_,?_,next_free G H a x hout (by omega),hout⟩
  · rw [hreg]
    rfl
  · have := Arg.finish_size
    omega

end GraphicMI.Ram.Raw
