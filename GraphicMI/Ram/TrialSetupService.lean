module

public import GraphicMI.Ram.TrialSetupRun

/-! # A relocatable subroutine that samples both arrays and prepares a trial -/

@[expose] public section
namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep WordRAM.Std TrialDraw
open scoped ENNReal

def sampleArgs : List Expr := [.reg 2,.reg 12,.reg 13,.reg 7,.reg 14,.reg 15]

def costArgs : List Expr := [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4,.reg 5,
    .reg 6,.reg 7,.reg 8,.reg 9,.reg 10,.reg 11]

def service (sample prep : ℕ) : Stmt :=
  .seq (.call 16 sample sampleArgs) (.call 16 prep costArgs)

def block (u : ℕ) : List Stmt :=
  [service (u+2) (u+3),service (u+2) (u+4),TrialDraw.draw,
   pair (u+5) (u+6),split (u+5) (u+6),Perturb.prepare,copy]

def Ptr.args (v : Ptr) (m N R : ℕ) (flip : Bool) (n h t : ℕ) :=
  v.params m N R flip ++ [n,modulus n,v.base+h,v.base+h+t]

/-- The exact draw cost, the bound on the whole call, and the resulting
heap. `h` is the number of independent perturbations, `t` the number of
update words. The number `d` includes rejected words. -/
def Finished (w : ℕ) (p : Program) (f r : ℕ) (st : State) (args : List Expr)
    (ω : Bits) (q h t T : ℕ) (bill : ℝ≥0∞) (hf : Heap) (Q : Assn) :=
  ∃ d z k, q = d*w ∧ (charge sampleArgs h t d : ℝ≥0∞) = 6 + bill + 2 ∧
    Runs w p ω (.call r f args) st .normal z k ∧
    k ≤ charge sampleArgs h t d + T + argsSize args + 15 ∧
    z.pos = st.pos+q ∧ z.regs = Function.update st.regs r 0 ∧ Owned w hf Q z

variable {w n m N R h t f r q T : ℕ} {v : Ptr} {flip : Bool} {α : Type*}
  [Fintype α] {L : PrefixSampler α} {encode : α → List ℕ} {bill : Sampling.Cost}
  {P : Assn} {Q : α → Assn} {p : Program} {st : State} {args : List Expr}
  {hf : Heap} {τ : α} {ω : Bits}

/-- Interface for use at an arbitrary offset of the coin stream. -/
structure Works (w : ℕ) (p : Program) (f : ℕ) (v : Ptr) (m N R : ℕ) (flip : Bool)
    (n h t T : ℕ) (L : PrefixSampler α) (encode : α → List ℕ)
    (bill : Sampling.Cost) (P : Assn) (Q : α → Assn) : Prop where
  samples : Contract w R n h t L encode bill
  run : ∀ {st : State} {args : List Expr} {hf : Heap} {q : ℕ} {τ : α} {ω : Bits} (r : ℕ),
    WordsOk w st →
    evalArgs w st args = some (v.args m N R flip n h t) →
    v.base+h+t < 2^w → Owned w hf (Assn.free v.base (h+t) * P) st →
    L.read (skipBits st.pos ω) = some (q,τ) →
    Finished w p f r st args ω q h t T (bill (skipBits st.pos ω)) hf
      (Assn.list v.base (encode τ) * Q τ)

theorem service_works {sample prep : ℕ}
    (hs : p.procs[f]? = some (service sample prep))
    (hd : p.procs[sample]? = some draw) (hw : 1 < 2^w)
    (C : Contract w R n h t L encode bill) (hpos : Wide.KeepsPos w p prep)
    (hm : ∀ x, v.base+h+t < 2^w → Meets w p prep
      ((spec (v.params m N R flip) v.base (encode x) P (Q x)).withCost fun _ _ => T))
    (hQ : ∀ x, Flat (Q x)) :
    Works w p f v m N R flip n h t T L encode bill P Q := by
  refine ⟨C,?_⟩
  intro st args hf q τ ω r hs₀ hi ha hP hq
  let u := startState (v.args m N R flip n h t) st.mem st.pos
  have hu : WordsOk w u := wordsOk_startState (evalArgs_lt hs₀.1 hs₀.2 hi) hs₀.2
  have hdarg : Args w u sampleArgs R n v.base h t := rfl
  obtain ⟨d,y,he,hb,hr,hy⟩ := C.run 16 hd hw hdarg ha hq
  have hyr := hy.2.1
  have hcost : evalArgs w y costArgs = some (v.params m N R flip) := by
    simp only [evalArgs,costArgs,Expr.eval,hyr]
    rfl
  have hU : Owned w hf (Assn.free v.base (h+t) * P) u := hP
  have hY := hU.write hy (C.length _) (by omega)
  obtain ⟨z,k,hprep,hz,_,hk,hZ⟩ :=
    Owned.setup 16 ω (hm τ ha) hpos (Runs.wordsOk hr hu).1 hcost hY (hQ τ)
  have hrun : Runs w p ω (service sample prep) u .normal z (charge sampleArgs h t d+k+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,hr,hprep,rfl⟩)
  have hsix : argsSize sampleArgs = 6 := rfl
  rw [hsix,Nat.cast_ofNat] at hb
  refine ⟨d,{z with regs := Function.update st.regs r 0},_,he,hb,
    runs_call_iff.mpr ⟨_,_,_,_,_,hi,hs,hrun,rfl,rfl,rfl⟩,?_,hz.trans hy.1,rfl,hZ⟩
  rw [show argsSize costArgs = 12 by rfl] at hk
  omega

theorem Finished.bound {B : ℝ≥0∞} (hF : Finished w p f r st args ω q h t T B hf P) :
    ∃ z k, Runs w p ω (.call r f args) st .normal z k ∧
      (k : ℝ≥0∞) ≤ B + ((T + argsSize args + 23 : ℕ) : ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs r 0 ∧ Owned w hf P z := by
  obtain ⟨d,z,k,_,hb,hr,hk,hz⟩ := hF
  refine ⟨z,k,hr,(Nat.cast_le.mpr hk).trans ?_,hz⟩
  simp only [Nat.cast_add,hb,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end GraphicMI.Ram.TrialSetup
