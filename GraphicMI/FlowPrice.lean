module

public import GraphicMI.FlowImplementation
public import GraphicMI.IntersectionPrice

/-! The same price certificate for the flow solver's chosen minimizers. -/

@[expose] public section

namespace GraphicMI.FlowImplementation

universe u v e

variable (F : FlowImplementation.{u,v,e}) {V : Type u} {W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A : ℕ}
  (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A)

noncomputable def price : E → ℤ := G.planPrice H (F.plans G H hn) hn a τ

theorem price_spec {I : Finset E} (h : F.attempt G H hn a b A τ = some I) :
    PriceSplit G.Forest H.Forest a I (F.price G H hn a τ)
      (fun e => a e - F.price G H hn a τ e) :=
  G.plan_price H (F.plans G H hn) hn a τ h

theorem unit_rank {I : Finset E} (h : F.attempt G H hn (fun _ => 1) b A τ = some I) :
    let S := Finset.univ.filter fun e => F.price G H hn (fun _ => 1) τ e = 1
    I.card = G.rank S + H.rank (Finset.univ \ S) :=
  G.rank_certificate H (F.price_spec G H hn (fun _ => 1) τ h)
    (G.plan_unit_price H (F.plans G H hn) hn τ)

end GraphicMI.FlowImplementation
