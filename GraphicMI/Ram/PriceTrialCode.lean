module

public import GraphicMI.Ram.PriceTrialHost
public import GraphicMI.Ram.PriceAttemptService
public import GraphicMI.Ram.PriceCandidate
public import GraphicMI.Ram.LoopLimits
public import GraphicMI.Ram.ForestPairSteps
import Mathlib.Tactic.Linarith

/-! The whole ordinary trial from the initial masks and two weight
columns, on every tape. Both invocations of the pair solver use the
same fixed program, including its tie-breaking rule. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep WordRAM.Std CentroidRoots MinCostFlow FlowDriver Reduction
open ForestRound (loop steps loop_pair spent)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

def trialCode (Q Q' : Program) (c c' f : ℕ) :=
  let run := f+3+(attemptCode Q Q' c c' (f+3)).length
  [trial run (f+3) (f+1),publish (f+2),copy] ++
    (attemptCode Q Q' c c' (f+3) ++ ([loop (run+1)] ++ steps Q c (run+1)))

variable {p Q Q' : Program} {n r m N c D b A c' D' W f d j k e ℓ : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N) (a : Fin m → ℤ)

theorem bill (ts : Fin (trialRounds N b A) → ℕ)
    {t s : ℕ} {T U : Finset (Fin m)} {L : Side G T N} {R : Side H U N} {w : Fin m → ℤ}
    {cert : Certified (Fin m)}
    (hf : Final L R a w Q Q' c D c' D' A cert t s)
    (hts : Real.log ((N : ℝ)+2)^ℓ * (∑ i, (ts i : ℝ)) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ)
    (ht : Real.log ((N : ℝ)+2)^ℓ * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ)
    (hs : Real.log ((N : ℝ)+2)^ℓ * (s : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ) :
    Real.log ((N : ℝ)+2)^ℓ *
      ((spent ts (trialRounds N b A-1)+20+(5*t+801*s)+publishCost m+220 : ℕ) : ℝ) ≤
      808*(m+1 : ℝ)*((N : ℝ)+2)^δ := by
  have hsum := ForestRound.spent_le ts (Nat.sub_le (trialRounds N b A) 1)
  rw [ForestRound.spent_all] at hsum
  have hc : publishCost m+240 ≤ t := by
    obtain ⟨u,hu,rfl⟩ := hf.2.1.1
    have hb := size_le_time hu.1
    have hl : m+1 ≤ (L.pair R).order.m :=
      (PriceBuild.vec_chosen L R w (prog Q c) (scale D+4)).1
    simp only [localSize,CodeOrder.instanceOf,CostNetwork.toInstance_m] at hb
    change (L.pair R).order.n+(L.pair R).order.m+2 ≤ u at hb
    unfold publishCost
    omega
  have htotal : spent ts (trialRounds N b A-1)+20+(5*t+801*s)+publishCost m+220 ≤
      (∑ i, ts i)+6*t+801*s := by omega
  have hl : 0 ≤ Real.log ((N : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr htotal) (pow_nonneg hl ℓ)) ?_
  push_cast
  linarith

theorem trial_ordinary (hp : p.HasAt f (trialCode Q Q' c c' f))
    (h : Reduction.Allowance Q c D N b e ℓ δ)
    (hprice : PriceOrder.Allowance Q' c' D' N b e ℓ δ)
    (hA : A ≤ N^e) (ha : ∀ i, (a i).natAbs ≤ A)
    (hd : 19 ≤ d) (hD : D ≤ d) (hD' : D' ≤ d) (he : e ≤ d)
    (hw : (k+d+1)*Ram.bits N ≤ W) (hj : j+3*(trialRounds N b A-1)+8 ≤ (N+2)^k)
    (hlo : (scale d+1)*Ram.bits N ≤ W) (hhi : W ≤ Ram.bits N / 4000 * Ram.bits N)
    (τ : AlgorithmTape (Fin m) N b A) :
    let w := perturb a N τ.1
    let result := PriceOrder.ordinary a X Y (prog Q c) (scale D+4) b A τ
    ∃ t : ℕ, (∀ q z, Meets W p f
      ((trialSpec X Y (negCosts w q) a z A (TrialDraw.classes τ.2) (trialRounds N b A-1)
        result W d j).withCost fun _ _ => t)) ∧
      Real.log ((N : ℝ)+2)^ℓ * (t : ℝ) ≤ 808*(m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro w result
  let run := f+3+(attemptCode Q Q' c c' (f+3)).length
  have hp' : p.HasAt (f+3)
      (attemptCode Q Q' c c' (f+3) ++ ([loop (run+1)] ++ steps Q c (run+1))) := tail_at hp
  have hrun : p.HasAt run ([loop (run+1)] ++ steps Q c (run+1)) := tail_at hp'
  have hsteps : p.HasAt (run+1) (steps Q c (run+1)) := tail_at hrun
  have hwD : (scale D+1)*Ram.bits N ≤ W := (Nat.mul_le_mul_right _ (by unfold scale; omega)).trans hlo
  have hA' := hA.trans (Nat.pow_le_pow_right (by have := h.1; omega) he)
  have hw' := (Project.room (show m ≤ N by simpa using X.size) hlo).1.wide
  let count := trialRounds N b A-1
  have hlim := ForestRound.source_limits X Y hd hD hw (u := count) (j := j) (by omega) hwD hhi
  obtain ⟨ts,hts,htime⟩ := ForestRound.ordinary_steps X Y hsteps hwD hhi h hA a ha τ
  obtain ⟨ht,hu,t,s,hf,ht',hs⟩ := candidate_final a X Y τ h hprice hA ha
  refine ⟨_,?_,bill a ts hf htime ht' hs⟩
  intro q z
  let e := LGraph.Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) w
  let state := trialState e (selected G m,selected H m) τ.2
  let T := fun i => (state i).1
  let U := fun i => (state i).2
  let cert := candidate a X Y τ (prog Q c) (scale D+4)
  have hh : result = guarded G H cert := candidate_guard a X Y τ (prog Q c) (scale D+4)
  rw [hh]
  have hloop := loop_pair X Y (negCosts w q) 1 1 (TrialDraw.classes τ.2) 0 T U ts
    (Q := Q) (c := c) (f := run) (go := run+1) hrun.head hlim (Nat.sub_le _ _)
    (fun i => hts i q)
  have hlast := hf.attempt X Y ht hu hd hD hD' hw (j := j+3*count) hj hA' hlo hhi (head_at hp') q z
  have hpub := publish_meets G H A cert (p := p) (f := f+1) (copyP := f+2) (N := N) (W := W)
    (hp.get (i := 1) (by simp [trialCode])) (hp.get (i := 2) (by simp [trialCode]))
  exact trial_meets X Y _ a z A _ T U ht hu cert rfl rfl (by omega) (runP := run) (lastP := f+3)
    (copyP := f+1) hp.head hloop hlast hpub

end GraphicMI.Ram.PriceLink
