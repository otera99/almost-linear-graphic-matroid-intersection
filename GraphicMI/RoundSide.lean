module

public import GraphicMI.Coupling
public import GraphicMI.ForestExchange
public import GraphicMI.ExchangeTrial

/-!
# From decoded routes to one-sided forest exchanges

The tree, the network, and the set of active regions may change between rounds.
Only the current state needs to be a spanning forest. The network may route
additional dependent sets.
-/

@[expose] public section

namespace GraphicMI

variable {V E R : Type*} [DecidableEq E] {G : LGraph V E} {T F : Finset E} {K : ℕ}

/-- A decoded routing with path and region witnesses. -/
structure DecodedRoute (R : Type*) (G : LGraph V E) (T F : Finset E) (K : ℕ) where
  out : E → E
  path : E → Finset E
  geom : ExchangeGeometry R F out path
  fundamental : ∀ e ∈ F, G.PathIn T e (path e)
  inj : Set.InjOn out (F : Set E)
  levels : ∀ e ∈ F, 2 * (geom.level (geom.region e) + 1) ≤ K

namespace DecodedRoute

variable (D : DecodedRoute R G T F K)

/-- Observation 14 follows because the path of a tree label can contain
only that label, even with parallel edges. -/
theorem valid (hT : G.Forest T) : ValidAssignment T F D.out := by
  refine ⟨?_, ?_, D.inj⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (D.fundamental e he).1 (D.geom.assigned e he)
  · intro e he het
    exact (D.fundamental e he).tree_label hT het (D.geom.assigned e he)

theorem preserve (hT : G.SpanningForest T) (hK : 0 < K) (j : Fin K) :
    G.SpanningForest (exchanged T (exchangeClass F (D.geom.tag hK) j) D.out) :=
  G.class_spanning hT D.fundamental D.geom D.inj hK D.levels j

end DecodedRoute

/-- One routing network and the two structural properties required of it.
All carrier types can depend on the particular spanning forest. -/
structure RoundSide (G : LGraph V E) (T : Finset E) (K : ℕ) where
  Node : Type*
  Arc : Type*
  Region : Type*
  [nodes : Fintype Node]
  [arcs : Fintype Arc]
  [dec : DecidableEq Node]
  net : RoutingNetwork E Node Arc
  routes : ∀ I, G.Forest I → net.Routable I
  decode : ∀ F g, net.Routes F g →
    ∃ (f : E → E) (path : E → Finset E) (H : ExchangeGeometry Region F f path),
      (∀ e ∈ F, G.PathIn T e (path e)) ∧ Set.InjOn f (F : Set E) ∧
      ∀ e ∈ F, 2 * (H.level (H.region e) + 1) ≤ K

attribute [instance] RoundSide.nodes RoundSide.arcs RoundSide.dec

namespace RoundSide

variable (L : RoundSide G T K)

/-- Extract data from the existential decoding property. This is an existence
proof and makes no claim about the time to implement decoding. -/
noncomputable def decoded (g : L.Arc → ℕ) (h : L.net.Routes F g) :
    DecodedRoute L.Region G T F K :=
  Classical.choice (by
    obtain ⟨f, path, H, hp, hinj, hl⟩ := L.decode F g h
    exact ⟨⟨f, path, H, hp, hinj, hl⟩⟩)

end RoundSide

end GraphicMI
