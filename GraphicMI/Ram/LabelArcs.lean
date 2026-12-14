module

public import GraphicMI.Ram.PlainArcs
public import GraphicMI.Ram.Perturb

/-! One labelled arc per position, carrying the signed cost already
computed by the perturbation procedure. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

wram_def labelArcs (wr : ℕ) (dst,n,a,b,s,t) {
  for i in 0 .. n {
    dst := wr(dst,a,b+(1+i),1,mem[s+i],mem[t+i])
    a := a+1
  }
  return dst
}

variable {n : ℕ}

def labelRow (a b : ℕ) (z : Fin n → ℤ) (i : Fin n) := arcRow (a+i) (b+(1+i)) 1 (z i)

def labelSpec (n w : ℕ) : Spec (Fin n → ℤ) where
  pre z args := ⨆ (dst : ℕ) (a : ℕ) (b : ℕ) (s : ℕ) (t : ℕ),
    ⌜args = [dst,n,a,b,s,t] ∧ dst+n*15 < 2^w ∧ a+n < 2^w ∧ b+1+n < 2^w⌝ *
    Assn.list s (Perturb.signs z) * Assn.list t (Perturb.mags z) * Assn.free dst (n*15)
  post z args r := ⨆ (dst : ℕ) (a : ℕ) (b : ℕ) (s : ℕ) (t : ℕ),
    ⌜args = [dst,n,a,b,s,t] ∧ r = dst+n*15⌝ *
    Assn.list s (Perturb.signs z) * Assn.list t (Perturb.mags z) *
    Assn.list dst (arcListWords (List.ofFn (labelRow a b z)))

theorem labelArcs_meets {p : Program} {w f wr : ℕ}
    (hp : p.procs[f]? = some (labelArcs wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((labelSpec n w).withCost fun _ _ => 100*n+20) := by
  have hwr := writeArc_meets (w := w) hr
  sep_enter z with hd ha hb
  have hs : (Perturb.signs z).length = n := List.length_ofFn
  have ht : (Perturb.mags z).length = n := List.length_ofFn
  sep_for fun i => ⟨[dst+i*15,n,a+i,b,s,t,i], i ≤ n, 90*(n-i)+6,
    [Assn.list s (Perturb.signs z), Assn.list t (Perturb.mags z),
     Assn.list dst (arcListWords ((List.ofFn (labelRow a b z)).take i)),
     Assn.free (dst+i*15) ((n-i)*15)]⟩
  · have hsig : (Perturb.signs z)[i]'(by omega) = signWord (z ⟨i,hhi⟩) := by
      simp [Perturb.signs,Perturb.sign,signWord]
    have hval : (Perturb.mags z)[i]'(by omega) = (z ⟨i,hhi⟩).natAbs := by
      simp [Perturb.mags]
    sep_apply arc_open dst hhi
    sep_step from (z ⟨i,hhi⟩)
    have hclose := arc_close dst (labelRow a b z) hhi
    unfold labelRow at hclose
    sep_apply hclose
    sep_run
  · simp only [List.take_of_length_le
      (show (List.ofFn (labelRow a b z)).length ≤ n by simp)]
    sep_run
  · simp [arcListWords]
    exact Assn.credits_le_gc (by omega)

end GraphicMI.Ram
