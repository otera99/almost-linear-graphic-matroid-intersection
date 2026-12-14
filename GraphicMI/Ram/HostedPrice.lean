module

public import GraphicMI.Ram.Price

/-! The extra call recovers the prices of the exact same trajectory,
including restoration on labels removed during preprocessing. -/

@[expose] public section
namespace GraphicMI.FlowImplementation
open WordRAM Filter Topology

universe u v e

variable (F : FlowImplementation.{u,v,e}) (C : Ram.PriceProgram.{max u v e})
  {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A : ℕ}

def PriceReceipt (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A)
    (args : List Expr) (D t : ℕ) : Prop :=
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let u := G.liveProfit H a
  let P := F.plans G H hn (perturb u N (fun i => τ.1 i.val))
  let state := trialState (P.step (classBudget_pos N)) (L.start,R.start) τ.2
    (trialRounds N b A - 1)
  ∃ (hx : L.SpanningForest state.1) (hy : R.SpanningForest state.2),
    let M := (P.left _ hx).net
    let Q := (P.right _ hy).net
    let g := P.flow _ _ hx hy
    let S := (Coupling.network M Q (N+1) u).residual g
    ∃ π, C.Receipt args D N S π t ∧
      F.price G H hn a τ = G.extendPrice H a (PriceSplit.first u (Coupling.leftPrice M π))

theorem hosted_prices (args : List Expr) (b d : ℕ) :
    ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type u} {W : Type v} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
        [DecidableEq V] [DecidableEq W] [DecidableEq E]
        (G : LGraph V E) (H : LGraph W E) (hn : Fintype.card E ≤ N)
        (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ τ : AlgorithmTape E N b A, ∃ t : ℕ,
          F.PriceReceipt C G H hn a τ args D t ∧
          (t : ℝ) ≤ ((N : ℝ) + 2) ^ (1 + δ) := by
  obtain ⟨D,hD⟩ := C.residual args (13*48) (b+d+8+1)
  refine ⟨D,fun δ hδ => ?_⟩
  filter_upwards [hD δ hδ,eventually_ge_atTop 2] with N h hN
  intro A hA V W E _ _ _ _ _ _ G H hn a ha τ
  let L := G.restrict (G.embed H)
  let R := H.restrict (G.embed H)
  let u := G.liveProfit H a
  let ξ := fun i : G.Live H => τ.1 i.val
  let w := perturb u N ξ
  let P := F.plans G H hn w
  have hn' := (G.live_card H).trans hn
  obtain ⟨hl,hr,_⟩ := (F.solve L R N hn' (G.left_loopless H) (G.right_loopless H) w).property
  change P.left = _ at hl
  change P.right = _ at hr
  have hs := (P.spec (classBudget_pos N) hn').invariant (init := (L.start,R.start))
    ⟨L.start_spanning,R.start_spanning⟩ (trialRounds N b A - 1) τ.2
  let M := (P.left _ hs.1).net
  let Q := (P.right _ hs.2).net
  let g := P.flow _ _ hs.1 hs.2
  have hf : Fits N (13*48) (b+d+8+1)
      ((Coupling.network M Q N w).toInstance (Fintype.equivFin _) (Fintype.equivFin _)) := by
    unfold M Q
    rw [hl,hr]
    exact LGraph.network_fits hN hn' (G.left_loopless H) (G.right_loopless H)
      hs.1 hs.2 hA u (fun e => ha e.val) ξ
  have hopt := P.optimal _ _ hs.1 hs.2
  have hc : ∀ i, ((Coupling.network M Q (N+1) u).cost i).natAbs ≤ N^(b+d+8+1) := by
    rintro (i|j|x|z)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change (-u x).natAbs ≤ _
      rw [Int.natAbs_neg]
      exact (ha x.val).trans (hA.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact Nat.zero_le _
  obtain ⟨π,t,hrun,ht⟩ := h _ _ g (Coupling.restore_min M Q u g hn' hn' ξ hopt) hf hc
  refine ⟨t,⟨hs.1,hs.2,π,hrun,?_⟩,ht⟩
  obtain ⟨f,hbest,hread,_⟩ := hrun
  exact congrArg (fun p => G.extendPrice H a (PriceSplit.first u p))
    (Coupling.rawPrice_eq_of_reads M Q u g hn' hn' ξ hopt hbest hread)

end GraphicMI.FlowImplementation
