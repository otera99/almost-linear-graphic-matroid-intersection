module

public import GraphicMI.DecodeMask

/-!
# Observations 13–14 and Lemma 19 with a computed update

The starting connector, the region level and two branch labels suffice
for the tag. Only inputs in the chosen class require an upward walk.
The paths and routed prefixes used in the geometry proof are never
constructed by the update program.
-/

@[expose] public section

namespace GraphicMI.Gates.Layout

variable {V E O D R : Type*} {N : Gates E O D} {G : LGraph V E}
  [DecidableEq E] {T F : Finset E} {K M m : ℕ} {H : N.Realization G}
  (L : Layout R H T K)

def rowTag (f : Arc E O D → ℕ) (e : E) : Fin K :=
  let b := firstSide f e
  ⟨2 * L.level (L.region e) + if L.side e b < L.side e (!b) then 0 else 1,
    by have := L.levels e; split <;> omega⟩

def maskUpdate (idx : E ≃ Fin m) (u : Vector Bool m) (active : E → Bool)
    (bound : ℕ) (f : Arc E O D → ℕ) (j : Fin K) : Vector Bool m × ℕ :=
  ExchangeMask.update idx u (fun e => active e && decide (L.rowTag f e = j)) (H.row bound f)

variable [Fintype E] [Fintype O] [Fintype D] [DecidableEq O] [DecidableEq D]
  {f : Arc E O D → ℕ} {bound : ℕ}

/-- The computational data of the decoded routing are fixed by the
program. The existential witness stores the geometry for the proof. -/
theorem row_decode (hf : (N.network 1 M).Routes F f) (hb : Fintype.card D ≤ bound)
    (hK : 0 < K) :
    ∃ X : DecodedRoute R G T F K, X.out = (fun e => (H.row bound f e).1) ∧
      X.geom.tag hK = L.rowTag f ∧
      ∀ e ∈ F, ∃ o, H.edge o = X.out e ∧ N.Takes f e o := by
  let out (e) := (H.row bound f e).1
  obtain ⟨A, hi, hr, hl, hs, ht, htake⟩ :=
    L.geometry_of_assignment hf (firstSide f) out (fun _ he => H.row_spec hf he hb)
  have levels (e) : 2 * (A.level (A.region e) + 1) ≤ K := by
    rw [hl, hr]
    exact L.levels e
  refine ⟨⟨out, L.path, A, fun e _ => L.paths e, hi, fun e _ => levels e⟩, rfl, ?_, htake⟩
  change A.tag hK = L.rowTag f
  funext e
  apply Fin.ext
  rw [A.tag_val hK e (levels e), ExchangeGeometry.index, hl, hr, hs, ht]
  rfl

variable {idx : E ≃ Fin m} {u : Vector Bool m} {active : E → Bool}

theorem maskUpdate_spec (hu : ExchangeMask.support idx u = T)
    (ha : ∀ e, active e = true ↔ e ∈ F)
    (hf : (N.network 1 M).Routes F f) (hb : Fintype.card D ≤ bound) (j : Fin K) :
    let z := L.maskUpdate idx u active bound f j
    ExchangeMask.support idx z.1 = exchanged T (exchangeClass F (L.rowTag f) j)
      (fun e => (H.row bound f e).1) ∧ z.2 ≤ Fintype.card D := by
  let selected := fun e => active e && decide (L.rowTag f e = j)
  let C := exchangeClass F (L.rowTag f) j
  have hC (e) : selected e = true ↔ e ∈ C := by simp [C, selected, ha]
  obtain ⟨hout, hc⟩ := ExchangeMask.update_spec idx u selected (H.row bound f) C hC
  rw [hu] at hout
  exact ⟨hout, hc.trans_le ((Finset.sum_le_sum_of_subset (exchangeClass_subset _ _ _)).trans
    (H.row_probes hf hb))⟩

/-- A single sample uses two scans of the label array and at most one
gate probe per gate across the whole chosen class. Its output is a
spanning forest and its sum over classes has the exact exchange marginal. -/
theorem maskUpdate_correct (hu : ExchangeMask.support idx u = T)
    (ha : ∀ e, active e = true ↔ e ∈ F) (hT : G.SpanningForest T)
    (hf : (N.network 1 M).Routes F f) (hb : Fintype.card D ≤ bound) (hK : 0 < K) :
    let z := L.maskUpdate idx u active bound f
    (∀ j, G.SpanningForest (ExchangeMask.support idx (z j).1) ∧ (z j).2 ≤ Fintype.card D) ∧
    ∀ e, (∑ j, edgeIndicator (ExchangeMask.support idx (z j).1) e) =
      (K : ℤ) * edgeIndicator T e + edgeIndicator F e -
        edgeIndicator (F.image fun i => (H.row bound f i).1) e := by
  obtain ⟨X, hrow, htag, _⟩ := L.row_decode hf hb hK
  let z := L.maskUpdate idx u active bound f
  have heq (j) : ExchangeMask.support idx (z j).1 =
      exchanged T (exchangeClass F (X.geom.tag hK) j) X.out := by
    rw [htag, hrow]
    exact (L.maskUpdate_spec hu ha hf hb j).1
  refine ⟨fun j => ⟨?_, (L.maskUpdate_spec hu ha hf hb j).2⟩, fun e => ?_⟩
  · exact (heq j).symm ▸ X.preserve hT hK j
  · have hv := X.valid hT.1
    change (∑ j, edgeIndicator (ExchangeMask.support idx (z j).1) e) = _
    simp only [heq, ← hrow]
    exact sum_exchanged hv.outputs hv.fixes hv.inj _ e

end GraphicMI.Gates.Layout
