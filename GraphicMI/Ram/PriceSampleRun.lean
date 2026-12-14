module

public import GraphicMI.Ram.PriceSample
import Mathlib.Tactic.Ring

/-! Joining the randomized setup to the deterministic trial on one heap.
The bound on coin consumption charges every rejected draw. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots TrialSetup TrialDraw Sampling
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {M m n r N b A W d j f t : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} (X : Source G N) (Y : Source H N)
    (v : Ptr) (u : TrialAddr) (w : Fin M → ℤ) (id : Fin m → Fin M)
    (τ : AlgorithmTape (Fin m) N b A) (result : Option (Certified (Fin m)))
    {p : Program} {code : List Stmt}

theorem body_run {st : State} {args : List Expr} {hf : Heap} {ω : Bits}
    (hp : p.HasAt f code) (hd : ∀ s ∈ code, s.NoRand)
    (hm : Meets W (Padded.program f code) f
      ((bodySpec X Y v u (w ∘ id) τ (trialRounds N b A-1) W d j result).withCost fun _ _ => t))
    (hw : WordsOk W st) (hs : u.start ≤ frontier N d j)
    (hvs : evalArgs W st args = some (arguments (G := G) (H := H) (N := N) v u A
      (trialRounds N b A-1)))
    (ho : Owned W hf (active X Y v u (w ∘ id) τ W * retained (G := G) (H := H) v τ w id) st) :
    ∃ z k last, Runs W p ω (.call 42 f args) st .normal z k ∧
      z.pos = st.pos ∧ z.regs = Function.update st.regs 42 last ∧
      k ≤ argsSize args + t + 1 ∧ last ≤ frontier N d (finalSlot j N b A) ∧
      Owned W hf (samplePost X Y v u w id τ W result last) z := by
  obtain ⟨hf',hpre,back⟩ := ho.split (flat_active X Y v u (w ∘ id) τ)
  have hi := hpre.mono (body_pre X Y v u (w ∘ id) τ result (count := trialRounds N b A-1) hs)
  obtain ⟨z,k,last,hr,hpos,hregs,hk,hpost⟩ := Owned.call_at (x := ()) 42 ω hp hd hm hw hvs hi
    (body_flat X Y v u (w ∘ id) τ result _)
  obtain ⟨hh,hq,hrest⟩ := hpost.mono (body_post X Y v u (w ∘ id) τ result last)
  obtain ⟨hl,hq'⟩ := Assn.pure_mul_apply.mp hq
  exact ⟨z,k,last,hr,hpos,hregs,hk,hl,back ⟨hh,hq',hrest⟩⟩

theorem sample_run {prep solve : ℕ}
    (hp : p.procs[f]? = some (sample prep solve))
    (hp' : p.HasAt solve code) (hd : ∀ s ∈ code, s.NoRand)
    (hm : Meets W (Padded.program solve code) solve
      ((bodySpec X Y v u (w ∘ id) τ (trialRounds N b A-1) W d j result).withCost fun _ _ => t))
    (hslots : v.base+m+ordinaryCount N b A < 2^W) (hs : u.start ≤ frontier N d j)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W)
    (hsetup : Works W p prep v m N (perturbRange N b) true (classBudget N) m
      (ordinaryCount N b A) (pairTime m)
      (ordinarySampler (Equiv.refl (Fin m)) hr A hc)
      (fun τ => values τ.1 ++ classes τ.2)
      (arrays (Equiv.refl (Fin m)) hr hc (classBudget_pos _) (ordinaryCount N b A))
      (pairInput (-w) id (selected G m) (selected H m) v)
      (fun τ => pairResult (-w) id true (selected G m) (selected H m) v N τ.1)) :
    SampleRun X Y v u w id τ W d j p f result t hr hc := by
  unfold SampleRun
  intro L bill st args hf q ω reg hw hargs ho hread
  let z := startState (sampleArgs (G := G) (H := H) v u N b A) st.mem st.pos
  have hz : WordsOk W z := wordsOk_startState (evalArgs_lt hw.1 hw.2 hargs) hw.2
  obtain ⟨hf',hb,back⟩ := ho.split (flat_setup (G := G) (H := H) (N := N) v w id)
  have hready : Owned W (hf'.union hf) (setupHeap (G := G) (H := H) v w id N b A) z := hb
  obtain ⟨y,k₁,h₁,hk₁,hpos,hy,hy'⟩ := (hsetup.run 42 hz
    (setup_eval (G := G) (H := H) (st := st) v u) hslots hready hread).bound
  have hbefore := back hy'
  change Owned W hf (Assn.list v.base (values τ.1 ++ classes τ.2) *
    pairResult (-w) id true (selected G m) (selected H m) v N τ.1 * fixed X Y u (w ∘ id) W) y at hbefore
  rw [prepared] at hbefore
  obtain ⟨z',k₂,last,h₂,hpos',hregs,hk₂,hl,hfinal⟩ := body_run X Y v u w id τ result (ω := ω)
    hp' hd hm (Runs.wordsOk h₁ hz).1 hs (solve_eval (G := G) (H := H) (st := st) v u hy) hbefore
  have hret : Runs W p ω (.ret (.reg 42)) z' (.returned last) z' 2 := by
    refine runs_ret_iff.mpr ⟨last,?_,rfl,rfl,rfl⟩
    simp [Expr.eval,hregs]
  have he : Runs W p ω (sample prep solve) z (.returned last) z' (k₁+(k₂+2+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,hret,rfl⟩),rfl⟩)
  refine ⟨{z' with regs := Function.update st.regs reg last},_,last,
    runs_call_iff.mpr ⟨_,_,_,_,_,hargs,hp,he,rfl,rfl,rfl⟩,?_,hpos'.trans hpos,rfl,hl,hfinal⟩
  have hx : argsSize setupArgs = 16 := rfl
  have hx' : argsSize solveArgs = 26 := rfl
  rw [hx] at hk₁
  rw [hx'] at hk₂
  change (k₁ : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + _ at hk₁
  let other := argsSize args + (26+t+1)+5
  refine (Nat.cast_le.mpr (show _ ≤ k₁ + other by unfold other; omega)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hk₁ le_rfl).trans ?_
  rw [add_assoc,← Nat.cast_add]
  exact add_le_add le_rfl (Nat.cast_le.mpr (by unfold other; omega))

end GraphicMI.Ram.PriceLink
