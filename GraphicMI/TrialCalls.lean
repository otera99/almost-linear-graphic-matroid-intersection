module

public import GraphicMI.FlowBatch
public import GraphicMI.RoundSolver

/-!
# Word RAM calls on the actual trajectory

Each round starts with the pair of trees computed by the previous updates.
The program output is the encoded integral flow used to form that round's
candidate, including on tapes that ultimately lead to rejection.
-/

@[expose] public section

namespace GraphicMI.LGraph
open Filter Topology MinCostFlow WordRAM

variable {V W E : Type*} [Fintype E] [DecidableEq E] {N b A : ℕ}
  {G : LGraph V E} {H : LGraph W E} {w : E → ℤ}

namespace NetworkPlan

/-- Both the word size and the encoded flow returned in this particular state. -/
def Executes (P : G.NetworkPlan H N w) (p : Program) (c D : ℕ) (X Y : Finset E)
    (t : ℕ) : Prop :=
  ∃ (hx : G.SpanningForest X) (hy : H.SpanningForest Y),
    let net := Coupling.network (P.left X hx).net (P.right Y hy).net N w
    let I := net.toInstance (Fintype.equivFin _) (Fintype.equivFin _)
    let out := net.output (Fintype.equivFin _) (Fintype.equivFin _) (P.flow X Y hx hy)
    wordSize c I.encode ≤ D * (Nat.log 2 (N + 2) + 1) ∧
      ∀ ω, RunsTo (wordSize c I.encode) p I.encode ω out t

def TrialCalls (P : ∀ w, G.NetworkPlan H N w) (p : Program) (c D : ℕ) (δ : ℝ)
    (a : E → ℤ) (τ : AlgorithmTape E N b A) : Prop :=
  let L := P (perturb a N τ.1)
  let step := L.step (classBudget_pos N)
  let init := (G.start,H.start)
  ∃ t : Fin (trialRounds N b A) → ℕ,
    (∑ i, (t i : ℝ)) ≤ ((N : ℝ) + 2) ^ (1 + δ) ∧
    ∀ i, Executes L p c D (trialLeft step init i.val τ.2)
      (trialRight step init i.val τ.2) (t i)

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {p : Program} {c D d : ℕ} {K δ : ℝ} {ε : ℕ → ℝ} {a : E → ℤ}

theorem trial_calls (P : ∀ w, G.NetworkPlan H N w)
    (hN : 2 ≤ N) (hn : Fintype.card E ≤ N) (hl : G.Loopless) (hr : H.Loopless)
    (hplan : ∀ w, (P w).left = G.side hl hn ∧ (P w).right = H.side hr hn ∧
      (P w).Realized p c K ε)
    (hA : A ≤ N ^ d) (ha : ∀ e, (a e).natAbs ≤ A)
    (ht : ∀ I : Instance, I.IsValid → Fits N (13 * 48) (b + d + 8 + 1) I →
      ∀ t : ℕ, (t : ℝ) ≤ timeBound K ε I → CallBound c N (trialRounds N b A) D δ I t)
    (τ : AlgorithmTape E N b A) : TrialCalls P p c D δ a τ := by
  let R := trialRounds N b A
  let w := perturb a N τ.1
  let L := P w
  let step := L.step (classBudget_pos N)
  let init := (G.start,H.start)
  let X (i : Fin R) := trialLeft step init i.val τ.2
  let Y (i : Fin R) := trialRight step init i.val τ.2
  have h (i : Fin R) : ∃ t : ℕ, (R : ℝ) * t ≤ ((N : ℝ) + 2) ^ (1 + δ) ∧
      Executes L p c D (X i) (Y i) t := by
    have hs : G.SpanningForest (X i) ∧ H.SpanningForest (Y i) :=
      (L.spec (classBudget_pos N) hn).invariant (init := init)
        ⟨G.start_spanning,H.start_spanning⟩ i.val τ.2
    let net := Coupling.network (L.left _ hs.1).net (L.right _ hs.2).net N w
    let I := net.toInstance (Fintype.equivFin _) (Fintype.equivFin _)
    have fit : Fits N (13 * 48) (b + d + 8 + 1) I := by
      unfold I net L
      rw [(hplan w).1, (hplan w).2.1]
      exact network_fits hN hn hl hr hs.1 hs.2 hA a ha τ.1
    obtain ⟨t,hb,hf⟩ := (hplan w).2.2 _ _ hs.1 hs.2
    obtain ⟨hw,ht'⟩ := ht I (net.toInstance_valid _ _) fit t hb
    exact ⟨t,ht',hs.1,hs.2,hw,hf⟩
  choose t ht' hex using h
  exact ⟨t,sum_calls t (Real.rpow_nonneg (by positivity) _) ht',hex⟩

end NetworkPlan
end GraphicMI.LGraph
