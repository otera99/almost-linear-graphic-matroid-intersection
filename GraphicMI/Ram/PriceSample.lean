module

public import GraphicMI.Ram.PriceTrialFrame

/-! One sampled trial. The first 16 arguments are passed to the coin and
perturbation service. The next 26 give the deterministic round loop its
heap addresses. The result register contains the next free address. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots TrialSetup TrialDraw Sampling
open scoped ENNReal

def setupArgs : List Expr :=
  [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4,.reg 5,.reg 6,.reg 7,.reg 8,.reg 9,.reg 10,
    .reg 11,.reg 12,.reg 13,.reg 14,.reg 15]

def solveArgs : List Expr :=
  [.reg 16,.reg 17,.reg 18,.reg 19,.reg 20,.reg 21,.reg 22,.reg 23,.reg 24,.reg 25,
    .reg 26,.reg 27,.reg 28,.reg 29,.reg 30,.reg 31,.reg 32,.reg 33,.reg 34,.reg 35,
    .reg 36,.reg 37,.reg 38,.reg 39,.reg 40,.reg 41]

def sample (prep body : ℕ) : Stmt :=
  .seq (.call 42 prep setupArgs) (.seq (.call 42 body solveArgs) (.ret (.reg 42)))

def sampleCode (Q Q' : Program) (c c' f : ℕ) :=
  [sample (f+1) (f+8)] ++ (TrialSetup.block (f+1) ++ trialCode Q Q' c c' (f+8))

variable {M m n r N b A W d j : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} (X : Source G N) (Y : Source H N)
    (v : Ptr) (u : TrialAddr) (w : Fin M → ℤ) (id : Fin m → Fin M)
    (τ : AlgorithmTape (Fin m) N b A)

def drawArgs (m N b A : ℕ) :=
  v.args m N (perturbRange N b) true (classBudget N) m (ordinaryCount N b A)

noncomputable def sampleArgs (N b A : ℕ) :=
  drawArgs v m N b A ++ arguments (G := G) (H := H) (N := N) v u A (trialRounds N b A-1)

noncomputable def setupHeap (N b A : ℕ) :=
  Assn.free v.base (m+ordinaryCount N b A) *
    pairInput (-w) id (selected G m) (selected H m) v

noncomputable def samplePre (b A W : ℕ) :=
  setupHeap (G := G) (H := H) v w id N b A * fixed X Y u (w ∘ id) W

noncomputable def samplePost (W : ℕ) (result : Option (Certified (Fin m))) (last : ℕ) :=
  done X Y v u (w ∘ id) τ W result last * retained (G := G) (H := H) v τ w id

def finalSlot (j N b A : ℕ) := j+3*(trialRounds N b A-1)+6

def SampleRun (W d j : ℕ) (p : Program) (f : ℕ)
    (result : Option (Certified (Fin m))) (t : ℕ)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W) :=
  let L := ordinarySampler (Equiv.refl (Fin m)) hr A hc
  let bill := arrays (Equiv.refl (Fin m)) hr hc (classBudget_pos _) (ordinaryCount N b A)
  ∀ {st : State} {args : List Expr} {hf : Heap} {q : ℕ} {ω : Bits} (reg : ℕ),
    WordsOk W st →
    evalArgs W st args = some (sampleArgs (G := G) (H := H) v u N b A) →
    Owned W hf (samplePre X Y v u w id b A W) st →
    L.read (skipBits st.pos ω) = some (q,τ) →
    ∃ z k last, Runs W p ω (.call reg f args) st .normal z k ∧
      (k : ℝ≥0∞) ≤ bill (skipBits st.pos ω) +
        ((pairTime m+t+argsSize args+100 : ℕ) : ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs reg last ∧
      last ≤ frontier N d (finalSlot j N b A) ∧
      Owned W hf (samplePost X Y v u w id τ W result last) z

theorem flat_setup : Flat (setupHeap (G := G) (H := H) v w id N b A) := by
  unfold setupHeap pairInput TrialSetup.input
  repeat' first | apply Flat.list | apply Flat.mul

theorem setup_eval {st : State} :
    evalArgs W (startState (sampleArgs (G := G) (H := H) v u N b A) st.mem st.pos)
      setupArgs = some (drawArgs v m N b A) := rfl

theorem solve_eval {st z : State}
    (hz : z.regs = Function.update
      (startState (sampleArgs (G := G) (H := H) v u N b A) st.mem st.pos).regs 42 0) :
    evalArgs W z solveArgs = some (arguments (G := G) (H := H) (N := N) v u A (trialRounds N b A-1)) := by
  cases z
  simp only at hz
  subst_vars
  rfl

end GraphicMI.Ram.PriceLink
