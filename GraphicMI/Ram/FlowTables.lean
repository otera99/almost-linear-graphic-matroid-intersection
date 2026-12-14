module

public import GraphicMI.Ram.FlowWidth
public import GraphicMI.Ram.Price
public import GraphicMI.ScaledLocalCalls

/-! Relate the array program to the actual optimal flows, even if there are
ties. In particular the subroutine costs in the trial theorems can be used
without any additional cost for conversion between records and limbs. -/

@[expose] public section
namespace GraphicMI
open WordRAM MinCostFlow

universe u v w e x

namespace Ram

open FlowDriver

def TableRun (Q : Program) (c D N : ℕ) (I : Instance) (xs : List ℕ) (time : ℕ) : Prop :=
  let w := wordSize (scale D+4) (input N I)
  w ≤ widthBound D * bits N ∧
  ∀ ω, ∃ t, RunsTo w (prog Q c) (input N I) ω (result N I xs) t ∧ t ≤ time

variable {D N t c : ℕ} {Q : Program} {args : List Expr}

theorem Hosted.table {V A : Type*} {n m : ℕ} {P : CostNetwork V A}
    {ι : V ≃ Fin n} {σ : A ≃ Fin m} {g : A → ℕ}
    (h : Hosted Q c D N args (P.toInstance ι σ) (P.output ι σ g) t)
    (hg : ∀ a, g a ≤ P.cap a) (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    TableRun Q c D N (P.toInstance ι σ) (P.arcValues ι σ g) t :=
  h.fixed (P.output_readback ι σ hg) hN

theorem PriceProgram.Receipt.table {V A : Type u} [Fintype V] [Fintype A] [DecidableEq V]
    {C : PriceProgram.{u}} {P : CostNetwork V A} {π : V → ℤ}
    (h : C.Receipt args D N P π t) (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    ∃ f, P.augmented.Best (CostNetwork.supply V) f ∧ P.Reads f π ∧
      TableRun C.program C.c D N P.priceInput
        (P.augmented.arcValues (Fintype.equivFin _) (Fintype.equivFin _) f) t := by
  obtain ⟨f,hf,hπ,hh⟩ := h
  exact ⟨f,hf,hπ,hh.fixed (P.augmented.outputD_readback _ _ _ hf.1.1) hN⟩

end Ram

open Ram FlowDriver

theorem ScaledCall.Billed.table {V : Type v} {W : Type w} {E : Type e} {X : Type x}
    [DecidableEq E] {k l N D t : ℕ} {P : ScaledModel E X k l} {G : LGraph V E} {H : LGraph W E}
    {a : X → ℤ} {s : ScaledState G H} {C : ScaledCall.{u,v,w,e,x} P a N s}
    {F : ScaledSolver.{u}} {args : List Expr} (h : C.Billed F args D t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    TableRun F.program F.c D N C.input
      (C.net.arcValues (Fintype.equivFin _) (Fintype.equivFin _) (F.solve C.net).val) t :=
  h.2.table (F.solve C.net).property.1.1.1 hN

namespace FlowImplementation

variable {F : FlowImplementation.{u,v,e}} {V : Type u} {W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {N b A D : ℕ}

theorem RoundCalls.tables {hn : Fintype.card E ≤ N} {a : E → ℤ} {τ : AlgorithmTape E N b A}
    {args : List Expr} {t : Fin (trialRounds N b A) → ℕ}
    (h : F.RoundCalls G H hn a τ args D t)
    (hN : widthBound D * bits N ≤ bits N / 4000 * bits N) :
    let L := G.restrict (G.embed H)
    let R := H.restrict (G.embed H)
    let w := perturb (G.liveProfit H a) N (fun i => τ.1 i.val)
    let P := F.plans G H hn w
    let state := trialState (P.step (classBudget_pos N)) (L.start,R.start) τ.2
    ∀ i : Fin (trialRounds N b A), ∃ (hx : L.SpanningForest (state i.val).1)
        (hy : R.SpanningForest (state i.val).2),
      let net := Coupling.network (P.left _ hx).net (P.right _ hy).net N w
      TableRun F.program F.c D N (net.toInstance (Fintype.equivFin _) (Fintype.equivFin _))
        (net.arcValues (Fintype.equivFin _) (Fintype.equivFin _) (P.flow _ _ hx hy)) (t i) := by
  intro L R w P state i
  obtain ⟨hx,hy,hcall⟩ := h i
  exact ⟨hx,hy,hcall.table (P.optimal _ _ hx hy).1.1 hN⟩

end FlowImplementation
end GraphicMI
