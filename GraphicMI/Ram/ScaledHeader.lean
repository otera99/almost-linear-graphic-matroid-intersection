module

public import GraphicMI.Ram.ScaledSplitRun
public import GraphicMI.Ram.ScaledPairRun
public import GraphicMI.Ram.FreshDriver
public import GraphicMI.Ram.RawHeader
public import WordRAM.Expr

/-! A shared prologue calculates the scaled parameters and the rejection
sampling modulus. All array offsets are ordinary RAM words. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial
open WordRAM WordRAM.Sep WordRAM.Std TrialDraw

wram_def header (params env : ℕ) (N,b,A,k,l,x) {
  z := params(N,b,A,k,l,x)
  n := mem[x+5]
  r := env(n)
  return r
}

def headerCode (f : ℕ) : List Stmt :=
  [header (f+2) (f+1),envelope (f+3)] ++ TrialParams.block (f+2)

theorem header_no_rand (f : ℕ) : ∀ s ∈ headerCode f, s.NoRand := by
  intro s hs
  simp only [headerCode,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|h
  · wram_no_rand
  · wram_no_rand
  exact TrialParams.no_rand _ _ h

def headerTime (b w : ℕ) := TrialParams.time b w + 12*w + 80

def headerSpec (N b A k l x w : ℕ) : Spec Unit where
  pre _ args := ⌜args = [N,b,A,k,l,x] ∧ x+11 < 2^w⌝ * Assn.free x 11
  post _ _ r := ⌜r = modulus (scaledAlphabet k l N)⌝ *
    Assn.list x (TrialParams.output N b A k l)

variable {p : Program} {N b d w k l x f A : ℕ}

theorem header_meets (s : Fresh.Settings N b d w) (hA : A ≤ N^d)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)
    (hp : p.HasAt f (headerCode f)) :
    Meets w p f ((headerSpec N b A k l x w).withCost fun _ _ => headerTime b w) := by
  have h0 : p.procs[f]? = some (header (f+2) (f+1)) := hp.head
  have h1 : p.procs[f+1]? = some (envelope (f+3)) := hp 1 (by simp [headerCode])
  have h2 : p.HasAt (f+2) (TrialParams.block (f+2)) := tail_at hp
  have hw := (TrialSetup.widths s.big s.word).1
  have h3 := TrialParams.log_meets (p := p) (i := f+3) (j := f+6)
    (h2 1 (by simp [TrialParams.block])) (h2 4 (by simp [TrialParams.block])) hw
  have hdim := TrialParams.compute_meets h2 s.big hA hk hl uk ul s.word
  have henv := envelope_meets h1 h3 (scaled_modulus s.big hk hl uk ul s.word) hw
  have hz := (TrialParams.fits s.big hA uk ul s.word).small
  sep_enter obj
  sep_step from ()
  have hx : 5 < (TrialParams.output N b A k l).length := by simp [TrialParams.output]
  sep_apply Assn.list_eq_mid (a := x) hx
  sep_step
  sep_apply (Assn.list_eq_mid (a := x) hx).symm
  sep_step from ()
  sep_run
  all_goals first | exact hn | (unfold headerTime; omega)

end GraphicMI.Ram.ScaledTrial
