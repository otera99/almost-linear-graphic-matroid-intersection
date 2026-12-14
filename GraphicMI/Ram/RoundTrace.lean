module

public import GraphicMI.Ram.RoundPolicy

/-! Exact indexed trajectories. The output masks from each RAM round
agree with the state at the next time, including the optional update
after the last candidate has been obtained. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM CentroidRoots LGraph Reduction FlowDriver

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

def index {R : ℕ} (i : Fin R) : Fin (R-1+1) := ⟨i.val,by omega⟩

variable {Q : Program} {n r m N c D k l b d j A : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N) (h : Allowance Q c D N b d j δ)
    (hA : A ≤ N^d) (a : Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)

def Calls (Q : Program) (c D N offset t : ℕ) (S : ℕ → WordRAM.Spec Unit) :=
  ∀ {p : Program} {f w : ℕ}, p.HasAt f (rounds Q c f) →
    (scale D+1)*Ram.bits N ≤ w → w ≤ Ram.bits N / 4000 * Ram.bits N →
    Meets w p (f+offset) ((S w).withCost fun _ _ => 910*(t/1001))

include h hA ha

theorem ordinary_trace (τ : AlgorithmTape (Fin m) N b A) :
    let u := perturb a N τ.1
    let e := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) u
    let start := (selected G m,selected H m)
    let s := trialState e start τ.2
    Transcript N m (trialRounds N b A) j δ fun i t =>
      ∃ (ht : G.SpanningForest (s i.val).1) (hu : H.SpanningForest (s i.val).2),
        let L := X.stage ht
        let R := Y.stage hu
        let Z := L.pair R
        let xs := values Z.order (Z.net 1 1 u) Q c D N
        PairRun Q c D 1 1 L R u t ∧ ∀ z, Calls Q c D N 0 t fun w =>
          roundPairSpec L R (negCosts u z) 1 1 (τ.2 (index i,false)).val (τ.2 (index i,true)).val
            (s (i.val+1)).1 (s (i.val+1)).2 w c xs := by
  intro u e start s
  obtain ⟨time,htime,hbound⟩ := ordinary_trial X Y h hA a ha τ
  refine ⟨time,fun i => ?_,hbound⟩
  obtain ⟨ht,hu,hcall⟩ := htime i
  refine ⟨ht,hu,hcall,?_⟩
  intro z p f w hp hw hh
  have hs : s (i.val+1) =
      ((e (s i.val).1 (s i.val).2).next₁ (s i.val).1 (τ.2 (index i,false)),
       (e (s i.val).1 (s i.val).2).next₂ (s i.val).2 (τ.2 (index i,true))) := by
    unfold s
    rw [trialState,dite_eq_left (by omega)]
    rfl
  rw [hs]
  exact ordinary_round X Y hp hw hh (by have := h.1; omega) u ht hu
    (τ.2 (index i,false)) (τ.2 (index i,true)) z hcall

variable (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N) (hl' : l ≤ N)
include hk' hl'

theorem pair_trace
    (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) :
    let u := perturb a N τ.1
    let P := X.pairPlan Y (prog Q c) (scale D+4) hk hl u
    Transcript N m (scaledRounds N b A) j δ fun i t =>
      let s := P.state τ.2 i.val
      let s' := P.state τ.2 (i.val+1)
      let v := (τ.2 (index i)).val
      let L := X.stage s.1.property
      let R := Y.stage s.2.property
      let Z := L.pair R
      let xs := values Z.order (Z.net k l u) Q c D N
      PairRun Q c D k l L R u t ∧ ∀ z, Calls Q c D N 0 t fun w =>
        roundPairSpec L R (negCosts u z) k l
          (v/(2*l*classBudget N)) (v%(2*l*classBudget N)) s'.1.val s'.2.val w c xs := by
  intro u P
  obtain ⟨time,htime,hbound⟩ := pair_trial X Y h hA a ha hk hl hk' hl' τ
  refine ⟨time,fun i => ⟨htime i,?_⟩,hbound⟩
  intro z p f w hp hw hh
  have hs : P.state τ.2 (i.val+1) = P.next (P.state τ.2 i.val) (τ.2 (index i)) := by
    rw [ScaledPlan.state,dite_eq_left (by omega)]
    rfl
  rw [hs]
  exact pair_round X Y hp hw hh hk hl hk' hl' u (P.state τ.2 i.val) (τ.2 (index i)) z (htime i)

theorem split_trace (hsize : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let u := perturb (Sum.elim a a) N τ.1
    let P := X.splitPlan (prog Q c) (scale D+4) hk hl hsize u
    Transcript N m (scaledRounds N b A) j δ fun i t =>
      let s := P.state τ.2 i.val
      let s' := P.state τ.2 (i.val+1)
      let v := (τ.2 (index i)).val
      let L := X.stage s.1.property
      let R := X.stage s.2.property
      let Z := L.split (s := s) R
      let xs := values Z.order (Z.net k l u) Q c D N
      SplitRun Q c D k l s L R u t ∧ ∀ z z₂, Calls Q c D N 1 t fun w =>
        roundSplitSpec L R (negCosts (u ∘ Sum.inl) z) (negCosts (u ∘ Sum.inr) z₂) k l
          (v/(2*l*classBudget N)) (v%(2*l*classBudget N)) s'.1.val s'.2.val w c xs := by
  intro u P
  obtain ⟨time,htime,hbound⟩ := split_trial X h hA a ha hk hl hk' hl' hsize τ
  refine ⟨time,fun i => ⟨htime i,?_⟩,hbound⟩
  intro z z₂ p f w hp hw hh
  have hs : P.state τ.2 (i.val+1) = P.next (P.state τ.2 i.val) (τ.2 (index i)) := by
    rw [ScaledPlan.state,dite_eq_left (by omega)]
    rfl
  rw [hs]
  exact split_round X hp hw hh hk hl hk' hl' hsize u (P.state τ.2 i.val) (τ.2 (index i)) z z₂ (htime i)

end GraphicMI.Ram.Project
