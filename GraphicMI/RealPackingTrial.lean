module

public import GraphicMI.RealPacking
public import GraphicMI.Packing

/-!
# Actual packing attempts with comparison-based scores

Only the integer objective passed to Algorithm 3 is changed. The output
continues to include every indexed forest of the packing.
-/

@[expose] public section

namespace GraphicMI

theorem Restart.Guarantee.weaken {Ω X : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] {a : Ω → Option X} {P Q : X → Prop} {M : ℕ}
    (h : Restart.Guarantee a P M) (hq : ∀ x, P x → Q x) : Restart.Guarantee a Q M :=
  ⟨fun τ n x hx => hq x (h.correct τ n x hx), h.counts, h.probability, h.almostSure,
    h.attempts, h.expectedCost, h.costTail⟩

namespace LGraph

variable {V E : Type*} [DecidableEq E] {k N b : ℕ}

def Packed.MinCost {G : LGraph V E} (c : E → ℝ) (B : G.Packed k) : Prop :=
  (∀ I, G.Packing k I → I.card ≤ B.labels.card) ∧
    ∀ I, G.Packing k I → I.card = B.labels.card → (∑ e ∈ B.labels, c e) ≤ ∑ e ∈ I, c e

def Packed.MaxWeight {G : LGraph V E} (w : E → ℝ) (B : G.Packed k) : Prop :=
  ∀ I, G.Packing k I → (∑ e ∈ I, w e) ≤ ∑ e ∈ B.labels, w e

variable [Fintype E] [Fintype V] [DecidableEq V] (G : LGraph V E)
  (hn : 2 * Fintype.card E ≤ N) (hk : 1 ≤ k) (hkn : k ≤ N) (hN : 2 ≤ N) (hb : 0 < b)

include hN hb in
theorem packing_cost_guarantee (c : E → ℝ) :
    Restart.Guarantee (G.packingAttempt hn hk hkn (costScore c) b N)
      (Packed.MinCost c) (N ^ b) := by
  apply (G.packing_guarantee hn hk hkn hN hb (by omega : 1 ≤ N)
    (a := costScore c) (fun e => (costScore_bounds c e).2.trans
      (by exact_mod_cast (show Fintype.card E ≤ N by omega)))).weaken
  exact fun _ h => Packed.min_cost c h

include hN hb in
theorem packing_weight_guarantee (w : E → ℝ) :
    Restart.Guarantee (G.packingAttempt hn hk hkn (weightScore w) b N)
      (Packed.MaxWeight w) (N ^ b) := by
  apply (G.packing_guarantee hn hk hkn hN hb (by omega : 1 ≤ N)
    (a := weightScore w) (fun e => (weightScore_bounds w e).2.trans
      (by exact_mod_cast (show Fintype.card E ≤ N by omega)))).weaken
  exact fun _ h => Packed.max_weight w h

end LGraph

end GraphicMI
