module

public import GraphicMI.SamplingTrial
public import GraphicMI.SamplingTable
public import GraphicMI.AdaptiveArbor

/-!
# End-to-end prefix sampling estimates for the packing solvers

The charge includes both arrays of each visited subproblem. Its
expectation and tail include failed range draws and failed packing
trials. Invoke `Sampling.Estimate.restart` with the deterministic
per-trial time bound to get the total charge.
-/

@[expose] public section

namespace GraphicMI
open LGraph Adaptive Sampling WordRAM
open scoped ENNReal

namespace Sampling

variable {α β E : Type*} [Fintype E] [DecidableEq E] {d N b w A M m : ℕ}

theorem fixed_estimate [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : PrefixSampler α) {f : α → Option β} {valid : β → Prop}
    (h : Restart.Guarantee f valid M) (hm : 2 ≤ M) {c : Cost} {n : ℕ} (hc : Budget c n) :
    Estimate (Attempt.fixed S f) valid c n M := by
  refine estimate (Attempt.fixed_agrees S f)
    (fun ω y hy => h.correct (fun _ => S.value ω) 1 y hy) ?_ hm hc
  have he := MeasureTheory.Measure.map_apply (μ := coins) S.measurable_value
    ((Set.toFinite {x | f x = none}).measurableSet)
  rw [S.value_law] at he
  exact he.symm.le.trans (PrefixSampler.restart_reject h)

variable (order : Fin d ≃ E) (hp : Nat.clog 2 (perturbRange N b) ≤ w)

theorem algorithm_estimate (hc : Nat.clog 2 (classBudget N) ≤ w)
    {f : AlgorithmTape E N b A → Option β} {valid : β → Prop}
    (h : Restart.Guarantee f valid M) (hm : 2 ≤ M) :
    let t := Fintype.card (Fin (trialRounds N b A - 1 + 1) × Bool)
    Estimate (Attempt.fixed (algorithmSampler order hp A hc) f) valid
      (arrays order hp hc (classBudget_pos N) t) (d+1+(t+1)) M :=
  fixed_estimate _ h hm (arrays_budget _ _ _ _ _)

theorem scaled_estimate [NeZero m] (hc : Nat.clog 2 m ≤ w)
    {f : ScaledInput E m N b A → Option β} {valid : β → Prop}
    (h : Restart.Guarantee f valid M) (hm : 2 ≤ M) :
    Estimate (Attempt.fixed (scaledSampler order hp A hc) f) valid
      (arrays order hp hc (NeZero.pos _) (rounds N b A)) (d+1+(rounds N b A+1)) M :=
  fixed_estimate _ h hm (arrays_budget _ _ _ _ _)

end Sampling

namespace ScaledSolver

universe v e
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 550000
variable {V W : Type v} {E : Type e} [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {N b k l w A : ℕ} (F : ScaledSolver.{max v e}) (G : LGraph V E)
  (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
  (order : ∀ S : Finset E, Fin (Fintype.card (↥S ⊕ ↥S)) ≃ (↥S ⊕ ↥S))
  (hm : ∀ j, 2 ≤ j → j ≤ N → Nat.clog 2 (scaledAlphabet (j/2) (j-j/2) N) ≤ w)

theorem packing_estimate (hp : Nat.clog 2 (perturbRange N (b+1)) ≤ w)
    (hk : 2 ≤ k) (hK : k ≤ N) (a : E → ℤ)
    (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ i, a i ≤ (A : ℤ)) :
    let t := F.packTree G hg hn hk hK a b A
    let P : Source (PackCells E k N b A) := layerSource order hp hm
    Estimate (Attempt.tree P t) (Packed.Optimal a)
      (t.sampling P (layerWork order hp hm A) [])
      (factor N (b+1) A * (Nat.clog 2 k * Fintype.card E + (k-1))) (N^b) := by
  let t := F.packTree G hg hn hk hK a b A
  let P : Source (PackCells E k N b A) := layerSource order hp hm
  refine estimate (Attempt.tree_agrees P t)
    (fun _ _ h => F.packOnline_exact G hg hn hk hK a P h)
    (F.packOnline_reject G hg hn hk hK a P hb hA ha) (hk.trans (hK.trans (Nat.le_pow hb))) ?_
  apply t.scaled_budget P _ cellSize _ (layerWork_budget order hp hm)
  intro τ
  let D := LocalSplit.solver G hg hn (by omega) (b+1) A F
  exact (D.root_size hk hK a (Nat.clog 2 k - 1) τ).trans
    (by rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)])

theorem arbor_estimate (hp : Nat.clog 2 (perturbRange N (b+1+1)) ≤ w)
    (hN : 2 ≤ N) (hb : 0 < b) :
    let t := F.arborTree G hg hn b
    let P := arborSource order hp hm
    Estimate (Attempt.tree P t) SavedArborOutput.Valid
      (t.sampling P (fun i => layerWork order hp hm 1 i.2) [])
      (factor N (b+1+1) 1 * ((Nat.clog 2 (Fintype.card E) + 2) *
        (Nat.clog 2 N * Fintype.card E + N))) (N^b) := by
  let t := F.arborTree G hg hn b
  let P := arborSource order hp hm
  refine estimate (Attempt.tree_agrees P t)
    (fun _ _ h => F.arborOnline_exact G hg hn P h)
    (F.arborOnline_reject G hg hn P hN hb) (hN.trans (Nat.le_pow hb)) ?_
  apply t.scaled_budget P _ arborCellSize _ (fun i => layerWork_budget order hp hm i.2)
  intro τ
  exact Search.run_weight (F.arborAsk G hg hn b) (Endpoint.cover G) (Informed.finish hg)
    τ arborCellSize _ (F.arborAsk_weight G hg hn τ) _

open LocalSplit

/-- Corollary 4 uses one initial draw and a single shared cache for the
two verification trees. The estimate charges both arrays on each miss. -/
theorem both_estimate (H : LGraph W E) (hn : 2 * Fintype.card E ≤ N)
    (hk : 0 < k) (hl : 0 < l) (hkl : k+l ≤ N) [NeZero k] [NeZero l]
    (order₀ : Fin (Fintype.card (G.Live H)) ≃ G.Live H)
    (number : ∀ S : Finset (G.Live H), Fin (Fintype.card (↥S ⊕ ↥S)) ≃ (↥S ⊕ ↥S))
    (hp : Nat.clog 2 (perturbRange N (b+1)) ≤ w)
    (hc : Nat.clog 2 (scaledAlphabet k l N) ≤ w) (a : E → ℤ)
    (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ i, a i ≤ (A : ℤ)) :
    let L := G.restrict (G.embed H)
    let R := H.restrict (G.embed H)
    let hN : Fintype.card (G.Live H) ≤ N := (G.live_card H).trans (by omega)
    let Q := L.pairSchedule R (G.left_loopless H) (G.right_loopless H) hN hk hl
    let X := LocalSplit.solver L (G.left_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
    let Y := LocalSplit.solver R (G.right_loopless H) (G.pair_size H hn) (by omega) (b+1) A F
    let S := scaledSampler order₀ hp A hc
    let P : Source (PairCells (G.Live H) N b A) := layerSource number hp hm
    let ts := fun t => X.bothTrees Y k l
      (ScaledPlan.run (Q.plan F) (G.liveProfit H a) (b+1) A t)
    let r := rounds N (b+1) A
    let first := arrays order₀ hp hc (scaledAlphabet_pos hk hl N) r
    let work := fun ω => first ω +
      (ts (S.value ω)).sampling P (layerWork number hp hm A) [] (S.rest ω)
    let m := Fintype.card (G.Live H)
    Estimate (Attempt.initial P S ts (G.restoreBoth H)) (DoublePacking.Optimal a) work
      (m+1+(r+1)+factor N (b+1) A * (2 * Nat.clog 2 N * m + (k-1+(l-1)))) (N^b) := by
  intro L R hN Q X Y S P ts r first work m
  refine estimate (Attempt.initial_agrees P S ts (G.restoreBoth H))
    (fun _ _ h => F.bothOnline_exact G H hn hk hl hkl a S P h)
    (F.bothOnline_reject G H hn hk hl hkl a S P hb hA ha)
    ((show 2 ≤ N by omega).trans (Nat.le_pow hb)) ?_
  have hb₀ : Budget first (m+1+(r+1)) := arrays_budget order₀ hp hc _ _
  refine hb₀.add (Budget.branches S (fun t => (ts t).sampling P (layerWork number hp hm A) [])
    (fun t => ?_))
  apply (ts t).scaled_budget P _ cellSize _ (layerWork_budget number hp hm)
  intro τ
  let I := ScaledPlan.run (Q.plan F) (G.liveProfit H a) (b+1) A t
  exact (X.bothTrees_size Y k l I τ).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ I.card_le_univ) _)

end ScaledSolver
end GraphicMI
