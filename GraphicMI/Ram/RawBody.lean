module

public import GraphicMI.Ram.RawTrial

/-! Sequential composition including all argument evaluation, both
deterministic calls and their return steps. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup TrialDraw Normalize Sampling
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

variable {n r m N b A W f k₁ t d j q : ℕ} {p : Program} {hf : Heap} {st z : State}
    {args : List Expr} {ω : Bits}
    (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (x : Addr)
    (X : Src G (live G H) N) (Y : Src H (live G H) N) (τ : AlgorithmTape (Fin (live G H).card) N b A)
    (C : Option (Certified (Fin (live G H).card)))

def time (m c b W t : ℕ) := pairTime c+t+100+extra m c b W

theorem time_eq (m c N b A W t : ℕ) :
    time m c b W t + 50*(c+1+(ordinaryCount N b A+1)) =
        PriceLink.allowance c N b A t + extra m c b W := by
  unfold time PriceLink.allowance
  omega

theorem body_run
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W)
    (hp : p.procs[f]? = some (body (f+1) (f+28) (f+25)))
    (hp' : p.HasAt (f+25) (commitCode (f+25)))
    (ha : ∀ i, (a i).natAbs ≤ A) (hw : 36 < 2^W) (hb : 2*A < 2^W)
    (hlim : trialRounds N b A < 2^W)
    (hstart : (x.call m (live G H).card N b A).start < 2^W)
    (hbound : frontier N d (PriceLink.finalSlot (j+1) N b A) < 2^W)
    (hword : WordsOk W st) (hi : evalArgs W st args = some (x.args m N b A))
    (hprep : Prepared G H a x X Y b A W p (f+1) hf (startState (x.args m N b A) st.mem st.pos) z k₁)
    (hS : PriceLink.SampleRun X Y (x.trial m (live G H).card N b A)
      (x.call m (live G H).card N b A) a (Restrict.index (live G H)) τ W d (j+1) p (f+28) C t hr hc)
    (hq : (ordinarySampler (Equiv.refl (Fin (live G H).card)) hr A hc).read (skipBits st.pos ω) =
      some (q,τ)) (reg : ℕ) :
    let c := (live G H).card
    let bill := arrays (Equiv.refl (Fin c)) hr hc (classBudget_pos _) (ordinaryCount N b A)
    ∃ y k last, Runs W p ω (.call reg f args) st .normal y k ∧
      (k : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + ((time m c b W t + argsSize args : ℕ) : ℝ≥0∞) ∧
      y.pos = st.pos+q ∧ y.regs = Function.update st.regs reg last ∧
      x.base < last ∧ last < 2^W ∧ last ≤ frontier N d (PriceLink.finalSlot (j+1) N b A) ∧
      Owned W hf (after G H a x W A last (C.map (restore G H a))) y := by
  intro c bill
  have h₁ := hprep.run ω
  have hwz := (Runs.wordsOk h₁ (wordsOk_startState (evalArgs_lt hword.1 hword.2 hi) hword.2)).1
  have hh := read_header ((view hprep.heap).parts.2.parts.1)
  have ha' := (evaluate hprep.regs hh hw hlim hstart).1
  have hpz : z.pos = st.pos := hprep.pos
  obtain ⟨hf',hs,join⟩ := hprep.heap.split (sample_flat G H a x X Y)
  rw [← hpz] at hq
  obtain ⟨y,k₂,last,h₂,hk₂,hpos,hreg,hl,hout⟩ := hS 12 hwz ha' hs hq
  have hpost : Owned W hf (received G H a x X Y τ C W last) y := join hout
  obtain ⟨z',k₃,h₃,hpos',hreg',hk₃,hbase,hfinal⟩ := leave G H a x X Y τ C ω hp'
    ha hw hb hlim hstart (Runs.wordsOk h₂ hwz).1 (hprep.regs.keep hreg) hpost
  have hret : Runs W p ω (.ret (.reg 12)) z' (.returned last) z' 2 := by
    refine runs_ret_iff.mpr ⟨last,?_,rfl,rfl,rfl⟩
    simp [Expr.eval,hreg',hreg]
  have he : Runs W p ω (body (f+1) (f+28) (f+25)) (startState (x.args m N b A) st.mem st.pos)
      (.returned last) z' (k₁+(k₂+(k₃+2+1)+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,
      runs_seq_iff.mpr (.inr ⟨_,_,_,h₃,hret,rfl⟩),rfl⟩),rfl⟩)
  rw [hpz] at hpos hk₂
  refine ⟨{z' with regs := Function.update st.regs reg last},_,last,
    runs_call_iff.mpr ⟨_,_,_,_,_,hi,hp,he,rfl,rfl,rfl⟩,?_,hpos'.trans hpos,rfl,
    hbase,hl.trans_lt hbound,hl,hfinal⟩
  have ht : k₁ ≤ launchCost m c b W+12 := hprep.time
  have hs := Arg.call_size
  change (k₂ : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + ((pairTime c+t+argsSize Arg.call+100 : ℕ) : ℝ≥0∞) at hk₂
  let other := argsSize args + k₁ + k₃ + 6
  refine (Nat.cast_le.mpr (show _ ≤ k₂+other by unfold other; omega)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hk₂ le_rfl).trans ?_
  rw [add_assoc,← Nat.cast_add]
  exact add_le_add le_rfl (Nat.cast_le.mpr (by unfold other time extra; omega))

end GraphicMI.Ram.Raw
