module

public import GraphicMI.AdaptiveArborQuery

/-!
# The sparse informed arboricity trial

Only the two retained endpoint reports are needed at the end. A report
keeps the rank witness derived from the same root sample as the packing.
The full-table and prefix sampling experiments have identical output laws,
including the witness and both endpoint partitions.
-/

@[expose] public section

namespace GraphicMI.ScaledSolver
open LGraph Adaptive WordRAM Restart
open scoped ENNReal

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 400000

universe v e
variable {V : Type v} {E : Type e} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {N b w : ℕ} (F : ScaledSolver.{max v e}) (G : LGraph V E) (hg : G.Loopless)
  (hn : Fintype.card (E ⊕ E) ≤ N)

noncomputable def arborSource
    (order : ∀ S : Finset E, Fin (Fintype.card (↥S ⊕ ↥S)) ≃ (↥S ⊕ ↥S))
    (hp : Nat.clog 2 (perturbRange N (b+1+1)) ≤ w)
    (hm : ∀ j, 2 ≤ j → j ≤ N → Nat.clog 2 (scaledAlphabet (j/2) (j-j/2) N) ≤ w) :
    Source (ArborCell (E := E) (N := N) b) :=
  fun i => layerSource order hp hm i.2

noncomputable def arborTree (b : ℕ) :
    Tree (ArborCell (E := E) (N := N) b) (Option G.SavedArborOutput) :=
  Search.run (F.arborAsk G hg hn b) (Endpoint.cover G) (Informed.finish hg) (Fintype.card E)

variable (σ : Table (ArborCell (E := E) (N := N) b))

theorem arborTree_eval :
    (F.arborTree G hg hn b).eval σ = (F.informed G hg hn b).attempt hg (arborLayers σ) :=
  (F.informed G hg hn b).search_eq (arborLayers σ) hg _ σ (F.arborAsk_eval G hg hn σ)

/-- The charge list matches the one used for the flow-call receipts in
`ScaledSolver.ArborCosts`. Each retained endpoint is reused for free. -/
theorem arborTree_charge (weight : ArborKey E N → ℕ) :
    let Q := F.informed G hg hn b
    let r := Q.result (arborLayers σ)
    (F.arborTree G hg hn b).weight weight σ ≤
      ((r.hi :: (r.hi - 1) :: r.queries).map
        (fun j => (F.arborAsk G hg hn b j).weight weight σ)).sum := by
  let Q := F.informed G hg hn b
  have hp : Search.passes (F.arborAsk G hg hn b) (Endpoint.cover G) σ =
      coverTest (Q.labels (arborLayers σ)) := by
    funext k
    exact (congrArg (Endpoint.cover G k) (F.arborAsk_eval G hg hn σ k)).trans
      (Q.endpoint_test (arborLayers σ) k)
  have h := Search.run_charge (F.arborAsk G hg hn b) (Endpoint.cover G) (Informed.finish hg)
    σ weight (Fintype.card E)
  rw [hp] at h
  exact h

variable (P : Source (ArborCell (E := E) (N := N) b))

noncomputable def arborOnline (ω : Bits) := (F.arborTree G hg hn b).online P [] ω

theorem arborOnline_realized :
    ∀ᵐ ω ∂coins, ∃ q, (F.arborTree G hg hn b).read P [] ω =
      some (q,F.arborOnline G hg hn P ω) :=
  Tree.realized P _ []

theorem arborOnline_law (B : Option G.SavedArborOutput → Prop) :
    coins {ω | B (F.arborOnline G hg hn P ω)} =
      uniform (ArborTape E N b) {τ | B ((F.informed G hg hn b).attempt hg τ)} := by
  unfold arborOnline
  rw [Tree.law]
  simp only [F.arborTree_eval G hg hn]
  exact uniform_equiv arborLayers (fun τ => B ((F.informed G hg hn b).attempt hg τ))

theorem arborOnline_exact {ω : Bits} {out : G.SavedArborOutput}
    (h : F.arborOnline G hg hn P ω = some out) : out.Valid := by
  obtain ⟨τ,ht⟩ := (F.arborTree G hg hn b).online_table P ω
  rw [F.arborTree_eval] at ht
  exact (F.informed G hg hn b).exact hg (arborLayers τ) (ht.trans h)

theorem arborOnline_reject (hN : 2 ≤ N) (hb : 0 < b) :
    coins {ω | F.arborOnline G hg hn P ω = none} ≤ ((N^b : ℕ) : ℝ≥0∞)⁻¹ :=
  (F.arborOnline_law G hg hn P (· = none)).le.trans
    (PrefixSampler.restart_reject (F.saved_arbor_guarantee G hg hn hN hb))

theorem arborOnline_size (ω : Bits) :
    let log := ((F.arborTree G hg hn b).logged.online P [] ω).2
    (log.map (fun z => arborCellSize z.1)).sum ≤
      (Nat.clog 2 (Fintype.card E) + 2) * (Nat.clog 2 N * Fintype.card E + N) := by
  obtain ⟨τ,ht⟩ := (F.arborTree G hg hn b).logged.online_table P ω
  rw [← ht]
  exact Search.run_weight (F.arborAsk G hg hn b) (Endpoint.cover G) (Informed.finish hg)
    τ arborCellSize _ (F.arborAsk_weight G hg hn τ) _

end GraphicMI.ScaledSolver
