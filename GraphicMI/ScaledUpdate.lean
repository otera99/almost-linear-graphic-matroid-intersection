module

public import GraphicMI.ScaledEulerUpdate
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A scaled exchange with a common step size

Specialize the indexed update to arbitrary finite label sets. Choosing
numberings here is noncomputable. With numberings and indexed membership
provided as data, `scaledMaskUpdate` executes the same update directly.
-/

@[expose] public section

namespace GraphicMI

namespace ExchangeMask

variable {E : Type*} [DecidableEq E] {m : ℕ}

def encode (idx : E ≃ Fin m) (T : Finset E) : Vector Bool m :=
  Vector.ofFn fun j => decide (idx.symm j ∈ T)

theorem support_encode [Fintype E] (idx : E ≃ Fin m) (T : Finset E) :
    support idx (encode idx T) = T := by
  unfold support encode
  rw [MaxFlow.Euler.Indexed.get_tabulate idx (fun e => decide (e ∈ T))]
  ext
  simp

end ExchangeMask

namespace Gates.Layout

variable {V R E O D : Type*} {G : LGraph V E} {N : Gates E O D}
  [Fintype E] [Fintype D] [Fintype O] [DecidableEq E] [DecidableEq O] [DecidableEq D]
  {T F : Finset E} {d K M : ℕ} {f : Arc E O D → ℕ}
  {H : N.Realization G} (L : Layout R H T K)

set_option synthInstance.maxSize 2048 in
/-- The concrete Euler and class update specialized to finite types. -/
noncomputable def scaledNext (F : Finset E) (f : Arc E O D → ℕ)
    (hd : 0 < d) (j : Fin (2 * d * K)) : Finset E :=
  let idx := Fintype.equivFin E
  let ev := Fintype.equivFin (Node E O D)
  let ea := Fintype.equivFin (Arc E O D ⊕ E)
  let z := L.scaledMaskUpdate idx ev ea (ExchangeMask.encode idx T)
    (fun e => decide (e ∈ F)) (Fintype.card D) f hd j
  ExchangeMask.support idx z.1

set_option synthInstance.maxSize 2048 in
theorem scaledNext_count (hT : G.SpanningForest T)
    (hf : (N.network d M).Routes F f) (hd : 0 < d) (hK : 0 < K) :
    (∀ j, G.SpanningForest (L.scaledNext F f hd j)) ∧
      ∀ e, (2 * (d : ℤ) * K - d) * edgeIndicator T e + edgeIndicator F e ≤
        ∑ j, edgeIndicator (L.scaledNext F f hd j) e := by
  let idx := Fintype.equivFin E
  let ev := Fintype.equivFin (Node E O D)
  let ea := Fintype.equivFin (Arc E O D ⊕ E)
  have hs := L.scaledMaskUpdate_spec ev ea (ExchangeMask.support_encode idx T)
    (active := fun e => decide (e ∈ F)) (by simp) hT hf le_rfl hd hK
  exact ⟨fun j => (hs.1 j).1, hs.2⟩

include L in
/-- Lemma 24 in counting form. The last term is the supply of the
original candidate, independent of the multiplicity d. -/
theorem scaled_update_count (hT : G.SpanningForest T)
    (hf : (N.network d M).Routes F f) (hd : 0 < d) (hK : 0 < K) :
    ∃ next : Fin (2 * d * K) → Finset E, (∀ j, G.SpanningForest (next j)) ∧
      ∀ e, (2 * (d : ℤ) * K - d) * edgeIndicator T e + edgeIndicator F e ≤
        ∑ j, edgeIndicator (next j) e :=
  ⟨L.scaledNext F f hd, L.scaledNext_count hT hf hd hK⟩

/-- Equation (19) for this exact update, used by the scaled trial. -/
theorem scaledNext_spec (hT : G.SpanningForest T)
    (hf : (N.network d M).Routes F f) (hd : 0 < d) (hK : 0 < K) :
    (∀ j, G.SpanningForest (L.scaledNext F f hd j)) ∧
      ∀ e, (1 - 1 / (2 * (K : ℝ))) * (d * (edgeIndicator T e : ℝ)) +
        (1 / (2 * (K : ℝ))) * (edgeIndicator F e : ℝ) ≤
        d * mean (fun _ => 1 / (2 * (d : ℝ) * K))
          (fun j => edgeIndicator (L.scaledNext F f hd j) e) := by
  obtain ⟨hn, h⟩ := L.scaledNext_count hT hf hd hK
  refine ⟨hn, fun e => ?_⟩
  rw [mean, ← Finset.mul_sum, ← Int.cast_sum]
  have hc := Int.cast_le (R := ℝ) |>.mpr (h e)
  push_cast at hc
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  field_simp
  rw [Int.cast_sum]
  linarith

include L in
/-- Equation (19), with the same step on both branches even when their
multiplicities differ. The mean is over a single finite uniform draw. -/
theorem scaled_update (hT : G.SpanningForest T)
    (hf : (N.network d M).Routes F f) (hd : 0 < d) (hK : 0 < K) :
    ∃ next : Fin (2 * d * K) → Finset E, (∀ j, G.SpanningForest (next j)) ∧
      ∀ e, (1 - 1 / (2 * (K : ℝ))) * (d * (edgeIndicator T e : ℝ)) +
        (1 / (2 * (K : ℝ))) * (edgeIndicator F e : ℝ) ≤
        d * mean (fun _ => 1 / (2 * (d : ℝ) * K)) (fun j => edgeIndicator (next j) e) :=
  ⟨L.scaledNext F f hd, L.scaledNext_spec hT hf hd hK⟩

end Gates.Layout
end GraphicMI
