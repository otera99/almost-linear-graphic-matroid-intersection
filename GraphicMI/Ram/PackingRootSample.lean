module

public import GraphicMI.Ram.PackingRootBudget

/-! The root solver uses the actual compact representatives in memory.
The logical pair plan may use any fixed representatives. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup Normalize Fresh FlowDriver
open Fresh.Driver (Machine)
open ScaledTrial.Node (stride charge)
open Raw (Addr Src)
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2900000

variable {m n r N b A k l c D ℓ f j q ans dst : ℕ} {Q : Program} {δ : ℝ}
    {st : State} {hf : Heap} {ω : Bits}
    (C : Machine N b A) (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (x : Addr) (X X' : Src G (live G H) N) (Y Y' : Src H (live G H) N)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)

theorem run_sample (h : ForestRound.Ready Q c D N b C.d ℓ C.w δ)
    (hp : C.p.HasAt f (ScaledTrial.code Q c f)) (hQ : Q.IsDeterministic)
    (hprogram : C.Q = prog Q c) (hc : C.c = scale D+4) (hd : C.D = ForestRound.exponent D)
    (hA : A ≤ N^C.d) (ha : ∀ i, (a i).natAbs ≤ A)
    (hj : j+1 ≤ (N+2)^4) (hs : (callAddr x m (live G H).card N b A).start ≤ frontier N C.D (j+1))
    (hfit : (callAddr x m (live G H).card N b A).start < 2^C.w)
    (τ : Tape b A (pairTicket (live G H).card hk hl uk ul))
    (hσ : (C.s.sampler A (pairTicket (live G H).card hk hl uk ul)).read (skipBits st.pos ω) =
      some (q,τ))
    (hw : WordsOk C.w st) (hr : Regs m (live G H).card N b A k l C.env ans dst x st)
    (ho : Owned C.w hf (sample G H a x X' Y' b A C.w * rest G H x N b A k l) st) :
    let S := live G H
    let I := ScaledPlan.run (X.pairPlan Y C.Q C.c hk hl) (a ∘ Restrict.index S) b A τ
    ∃ z t last, Runs C.w C.p ω (.call 17 f Arg.call) st .normal z t ∧
      (t : ℝ≥0∞) ≤ C.s.bill A (pairTicket S.card hk hl uk ul) (skipBits st.pos ω) +
        charge N b C.w ℓ δ * ((S.card+1:ℕ):ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ last ≤ frontier N C.D (j+stride N b A) ∧
      evalArgs C.w z Arg.verify = some (verifyArgs m S.card N b A k l C.env ans dst last x) ∧
      Owned C.w hf (output G H a x I N b A C.w last) z := by
  intro S I
  let v := trial x m S.card N b A
  let u := callAddr x m S.card N b A
  have hseed : (ptr x m).base + pairSpace S.card (Sampling.rounds N b A) < 2^C.w := by
    change u.start < 2^C.w at hfit
    dsimp only [u,callAddr,ptr] at hfit ⊢
    omega
  obtain ⟨hv,hslots⟩ := pair_valid (ptr x m) (m := S.card) (Sampling.rounds N b A) hseed
  have hsmall := ScaledTrial.Node.constant h
  have hlim := (TrialParams.fits C.s.big hA uk ul C.s.word).long
  have ht := read_header (Raw.view ho).parts.2.parts.1.parts.1
  have hi := (evaluate hr ht hsmall hlim hfit).1
  rw [hd] at hs
  obtain ⟨t,run,htime⟩ := ScaledTrial.Pair.sampled X' Y' v u (-a)
    (Restrict.index S) true C.s h hp hQ hA (by simpa using ha) hk hl uk ul hj hv hslots hs hfit τ
  obtain ⟨hf',hs',back⟩ := ho.split (sample_flat G H a x X' Y')
  obtain ⟨z,t',last,hrun,hb,hpos,hregs,hlast,hout⟩ := run 17 hw hi hs' hσ
  have hh := back hout
  have hv' := verify_eval hr (Raw.view hh).parts.2.parts.1.parts.1 hregs hsmall hlim hfit
  refine ⟨z,t',last,hrun,sample_cost htime hb,hpos,?_,hv',?_⟩
  · rw [hd,stride,← Nat.add_assoc]
    exact hlast
  · unfold I
    rw [hprogram,hc,X.pairPlan_eq X' Y Y',← scores_eq G H a]
    exact take_output G H a x _ hh

end GraphicMI.Ram.PackingRoot
