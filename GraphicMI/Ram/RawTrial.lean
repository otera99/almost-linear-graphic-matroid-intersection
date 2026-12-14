module

public import GraphicMI.Ram.RawLeave
public import GraphicMI.Ram.RawBudget

/-! The ordinary trial has eleven external arguments and returns the
updated free address. One attempt and one time budget are used at all
addresses, for all caller frames, including subsequent restarts. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup TrialDraw Sampling
open scoped ENNReal

def body (launchP sampleP commitP : ℕ) : Stmt :=
  .seq (.call 11 launchP Arg.entry) (.seq (.call 12 sampleP Arg.call)
    (.seq (.call 13 commitP Arg.finish) (.ret (.reg 12))))

def code (Q Q' : Program) (c c' f : ℕ) :=
  [body (f+1) (f+28) (f+25)] ++ (launchCode (f+1) ++
    (commitCode (f+25) ++ PriceLink.sampleCode Q Q' c c' (f+28)))

theorem links {Q Q' p : Program} {c c' f : ℕ} (hp : p.HasAt f (code Q Q' c c' f)) :
    p.procs[f]? = some (body (f+1) (f+28) (f+25)) ∧
    p.HasAt (f+1) (launchCode (f+1)) ∧ p.HasAt (f+25) (commitCode (f+25)) ∧
    p.HasAt (f+28) (PriceLink.sampleCode Q Q' c c' (f+28)) := by
  have h : p.HasAt (f+1) (launchCode (f+1) ++
    (commitCode (f+25) ++ PriceLink.sampleCode Q Q' c c' (f+28))) := tail_at hp
  have h' : p.HasAt (f+25) (commitCode (f+25) ++ PriceLink.sampleCode Q Q' c c' (f+28)) :=
    tail_at h
  exact ⟨hp.head,head_at h,head_at h',tail_at h'⟩

variable {n r m : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (p : Program) (f W N b A d : ℕ)

def Trial (R : Attempt (Certified (Fin m))) (bill : Sampling.Cost) (t : ℕ) :=
  ∀ {j : ℕ} {x : Addr} {st : State} {hf : Heap} {args : List Expr} {q : ℕ}
      {ω : Bits} {result : Option (Certified (Fin m))} (reg : ℕ),
    j+1 ≤ (N+2)^4 → x.base ≤ frontier N d j →
    WordsOk W st → evalArgs W st args = some (x.args m N b A) →
    Owned W hf (before G H a x W) st →
    R.read (skipBits st.pos ω) = some (q,result) →
    ∃ z k last, Runs W p ω (.call reg f args) st .normal z k ∧
      (k : ℝ≥0∞) ≤ bill (skipBits st.pos ω) + ((t+argsSize args : ℕ) : ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs reg last ∧
      x.base < last ∧ last < 2^W ∧ last ≤ frontier N d (PriceLink.finalSlot (j+1) N b A) ∧
      Owned W hf (after G H a x W A last result) z

def Available (ℓ : ℕ) (δ : ℝ) :=
  let C := (Normalize.live G H).card
  let s := C+1+(ordinaryCount N b A+1)
  ∃ (R : Attempt (Certified (Fin m))) (bill : Sampling.Cost) (t : ℕ),
    Estimate R (Certified.Valid G H a) bill s (N^b) ∧
    Real.log ((N : ℝ)+2)^ℓ * ((t+50*s : ℕ) : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
    Trial G H a p f W N b A d R bill t

end GraphicMI.Ram.Raw
