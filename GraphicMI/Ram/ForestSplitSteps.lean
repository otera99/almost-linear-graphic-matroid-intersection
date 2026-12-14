module

public import GraphicMI.Ram.ForestPairSteps

/-! Split iterations use a shared representative column and two cost
arrays. The same time bound applies to any placement of these arrays. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM CentroidRoots LGraph Reduction FlowDriver Project

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {p Q : Program} {n m N c D k l b d j A f w : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} (X : Source G N) (hp : p.HasAt f (steps Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (h : Allowance Q c D N b d j δ)
    (hA : A ≤ N^d) (a : Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)

include hp hlo hhi h hA ha hk' hl'

theorem split_steps (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let u := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hsize u
    Transcript N m (scaledRounds N b A) j δ fun i t =>
      ∀ z z₂, splitStep X (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂)
        k l (TrialDraw.values τ.2) (2*l*classBudget N)
        (fun j => (P.state τ.2 j).1.val) (fun j => (P.state τ.2 j).2.val)
        p Q f w c D i.val t := by
  intro u P
  obtain ⟨time,hcall,htime⟩ := split_trace X h hA a ha hk hl hk' hl' hsize τ
  refine ⟨time,?_,htime⟩
  intro i z z₂
  let s := P.state τ.2 i.val
  obtain ⟨Hrun,Hcall⟩ := hcall i
  have hd := TrialDraw.indices_scaled (at_indices hp) (w := w) τ.2 (index i)
  exact ⟨s.1.property,s.2.property,_,split_at X hp hlo hhi s z z₂ hd Hrun Hcall⟩

end GraphicMI.Ram.ForestRound
