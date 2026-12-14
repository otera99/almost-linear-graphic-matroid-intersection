module

public import GraphicMI.Ram.ForestExactStep
public import GraphicMI.Ram.StepSpec

/-! The ordinary and common-packing traces supply all pair iterations.
Their bills are independent of the two addresses of the cost columns. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM CentroidRoots LGraph Reduction FlowDriver Project

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {p Q : Program} {n r m N c D k l b d j A f w : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N) (hp : p.HasAt f (steps Q c f))
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N)
    (h : Allowance Q c D N b d j δ)
    (hA : A ≤ N^d) (a : Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)

include hp hlo hhi h hA ha

theorem ordinary_steps (τ : AlgorithmTape (Fin m) N b A) :
    let u := perturb a N τ.1
    let e := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) u
    let start := (selected G m,selected H m)
    let s := trialState e start τ.2
    Transcript N m (trialRounds N b A) j δ fun i t =>
      ∀ z, pairStep X Y (negCosts u z) 1 1 (TrialDraw.classes τ.2) 0
        (fun j => (s j).1) (fun j => (s j).2) p Q f w c D i.val t := by
  intro u e start s
  obtain ⟨time,hcall,htime⟩ := ordinary_trace X Y h hA a ha τ
  refine ⟨time,?_,htime⟩
  intro i z
  obtain ⟨ht,hu,Hrun,Hcall⟩ := hcall i
  have hw : 1 < 2^w := lt_trans (show 1 < N from h.1) (Project.room (Nat.le_refl N) hlo).2.1
  have hd := TrialDraw.indices_ordinary (at_indices hp) hw τ.2 (index i)
  exact ⟨ht,hu,_,pair_at X Y hp hlo hhi ht hu z hd Hrun Hcall⟩

variable (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)
include hk' hl'

theorem pair_steps (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) :
    let u := perturb a N τ.1
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl u
    Transcript N m (scaledRounds N b A) j δ fun i t =>
      ∀ z, pairStep X Y (negCosts u z) k l (TrialDraw.values τ.2) (2*l*classBudget N)
        (fun j => (P.state τ.2 j).1.val) (fun j => (P.state τ.2 j).2.val)
        p Q f w c D i.val t := by
  intro u P
  obtain ⟨time,hcall,htime⟩ := pair_trace X Y h hA a ha hk hl hk' hl' τ
  refine ⟨time,?_,htime⟩
  intro i z
  let s := P.state τ.2 i.val
  obtain ⟨Hrun,Hcall⟩ := hcall i
  have hd := TrialDraw.indices_scaled (at_indices hp) (w := w) τ.2 (index i)
  exact ⟨s.1.property,s.2.property,_,
    pair_at X Y hp hlo hhi s.1.property s.2.property z hd Hrun Hcall⟩

end GraphicMI.Ram.ForestRound
