module

public import GraphicMI.RoundSide

/-!
# Coupled circulation rounds of Algorithm 1

The same round plan carries the selected flow, its network and its cost.
The plan can be instantiated with a certified solver. A separate finiteness
argument gives a plan when only mathematical existence is needed.
-/

@[expose] public section

namespace GraphicMI

section Minimum

variable {U A : Type*} [DecidableEq U] [Fintype A]

/-- A pure existence result for integral zero-demand circulations. -/
theorem CostNetwork.minimizer_exists (N : CostNetwork U A) : ∃ g, N.Minimizes g := by
  classical
  let Box := (a : A) → Fin (N.cap a + 1)
  let flow (x : Box) (a : A) := (x a).val
  let feasible := Finset.univ.filter fun x : Box => N.Circulation (flow x)
  let z : Box := fun _ => ⟨0, Nat.zero_lt_succ _⟩
  have hz : z ∈ feasible := Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.zero_circulation⟩
  obtain ⟨x, hx, hmin⟩ := feasible.exists_min_image (fun x => N.value (flow x)) ⟨z, hz⟩
  refine ⟨flow x, (Finset.mem_filter.mp hx).2, ?_⟩
  intro g hg
  let y : Box := fun a => ⟨g a, Nat.lt_succ_of_le (hg.1 a)⟩
  exact hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)

end Minimum

universe u₁ a₁ r₁ u₂ a₂ r₂

variable {V W E : Type*} [Fintype E] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {K M : ℕ} {w : E → ℤ}

/-- Two families of single-forest networks and a minimum-cost circulation
for each pair of valid states. M is the return capacity. -/
structure RoundPlan (G : LGraph V E) (H : LGraph W E) (K M : ℕ) (w : E → ℤ) where
  left : ∀ X, G.SpanningForest X → RoundSide.{_, _, u₁, a₁, r₁} G X K
  right : ∀ Y, H.SpanningForest Y → RoundSide.{_, _, u₂, a₂, r₂} H Y K
  flow : ∀ X Y (hX : G.SpanningForest X) (hY : H.SpanningForest Y),
    Coupling.Arc E (left X hX).Arc (right Y hY).Arc → ℕ
  optimal : ∀ X Y hX hY,
    (Coupling.network (left X hX).net (right Y hY).net M w).Minimizes (flow X Y hX hY)

namespace RoundPlan

variable (P : RoundPlan G H K M w)

section Decoding

variable (X Y : Finset E) (hX : G.SpanningForest X) (hY : H.SpanningForest Y)

noncomputable def decodeLeft :
    DecodedRoute (P.left X hX).Region G X (Coupling.selected (P.flow X Y hX hY)) K :=
  (P.left X hX).decoded (Coupling.left (P.flow X Y hX hY))
    (Coupling.decode _ _ _ _ _ (P.optimal X Y hX hY).1).1

noncomputable def decodeRight :
    DecodedRoute (P.right Y hY).Region H Y (Coupling.selected (P.flow X Y hX hY)) K :=
  (P.right Y hY).decoded (Coupling.right (P.flow X Y hX hY))
    (Coupling.decode _ _ _ _ _ (P.optimal X Y hX hY).1).2.1

/-- The step on an actual pair of spanning forests. -/
noncomputable def round (hK : 0 < K) : ExchangeRound E K where
  candidate := Coupling.selected (P.flow X Y hX hY)
  out₁ := (P.decodeLeft X Y hX hY).out
  out₂ := (P.decodeRight X Y hX hY).out
  tag₁ := (P.decodeLeft X Y hX hY).geom.tag hK
  tag₂ := (P.decodeRight X Y hX hY).geom.tag hK

end Decoding

/-- A total function for trialState. The empty branch is unreachable from
valid initial states and requires no default vertex, label or gate. -/
noncomputable def step (hK : 0 < K) (X Y : Finset E) : ExchangeRound E K := by
  classical
  exact if h : G.SpanningForest X ∧ H.SpanningForest Y then
    P.round X Y h.1 h.2 hK
  else
    ⟨∅, id, id, fun _ => ⟨0, hK⟩, fun _ => ⟨0, hK⟩⟩

variable (hK : 0 < K)

theorem step_eq {X Y : Finset E} (hX : G.SpanningForest X) (hY : H.SpanningForest Y) :
    P.step hK X Y = P.round X Y hX hY hK := by
  classical
  unfold step
  rw [dite_eq_left (And.intro hX hY)]

theorem candidate_eq {X Y : Finset E} (hX : G.SpanningForest X) (hY : H.SpanningForest Y) :
    (P.step hK X Y).candidate = Coupling.selected (P.flow X Y hX hY) := by
  rw [P.step_eq hK hX hY]
  rfl

theorem value_eq {X Y : Finset E} (hX : G.SpanningForest X) (hY : H.SpanningForest Y) :
    (Coupling.network (P.left X hX).net (P.right Y hY).net M w).value (P.flow X Y hX hY) =
      -∑ e ∈ (P.step hK X Y).candidate, w e := by
  rw [P.candidate_eq hK hX hY]
  exact (Coupling.decode _ _ _ _ _ (P.optimal X Y hX hY).1).2.2

/-- The hypotheses on deterministic rounds used by the trial success bound. -/
theorem spec (hM : Fintype.card E ≤ M) :
    ExchangeSpec G.Forest H.Forest (fun X Y => G.SpanningForest X ∧ H.SpanningForest Y)
      w (P.step hK) := by
  refine ⟨fun _ _ h => ⟨h.1.1, h.2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro X Y h J hJ
    rw [P.candidate_eq hK h.1 h.2]
    exact (Coupling.optimal _ _ _ _ hM _ (P.optimal X Y h.1 h.2)).2.2 J
      ((P.left X h.1).routes J hJ.1) ((P.right Y h.2).routes J hJ.2)
  · intro X Y h
    rw [P.step_eq hK h.1 h.2]
    exact (P.decodeLeft X Y h.1 h.2).valid h.1.1
  · intro X Y h
    rw [P.step_eq hK h.1 h.2]
    exact (P.decodeRight X Y h.1 h.2).valid h.2.1
  · intro X Y h j₁ j₂
    rw [P.step_eq hK h.1 h.2]
    exact ⟨(P.decodeLeft X Y h.1 h.2).preserve h.1 hK j₁,
      (P.decodeRight X Y h.1 h.2).preserve h.2 hK j₂⟩

/-- Mathematical instantiation using only existence of the single-side networks.
For a complexity proof, use the flow produced by the machine in the plan. -/
noncomputable def ofSides (M : ℕ) (w : E → ℤ)
    (hG : ∀ X, G.SpanningForest X → Nonempty (RoundSide G X K))
    (hH : ∀ Y, H.SpanningForest Y → Nonempty (RoundSide H Y K)) :
    RoundPlan G H K M w := by
  let L := fun X hX => Classical.choice (hG X hX)
  let R := fun Y hY => Classical.choice (hH Y hY)
  have solve := fun X Y hX hY =>
    (Coupling.network (L X hX).net (R Y hY).net M w).minimizer_exists
  exact ⟨L, R, fun X Y hX hY => Classical.choose (solve X Y hX hY),
    fun X Y hX hY => Classical.choose_spec (solve X Y hX hY)⟩

end RoundPlan

end GraphicMI
