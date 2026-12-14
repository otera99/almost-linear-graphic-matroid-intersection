module

public import GraphicMI.Preprocess

/-!
# A tape indexed by all original labels

An implementation can retain the original tape shape after loop removal.
Discarded perturbation symbols multiply every fiber by the same factor.
-/

@[expose] public section

namespace GraphicMI

namespace Restart

variable {Ω X Y Z : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

/-- Independent extra symbols do not change the relative rejection count. -/
theorem rejections_prod (e : Ω ≃ X × Y) (attempt : X → Option Z) {M : ℕ}
    (h : (Finset.univ.filter (fun x => attempt x = none)).card * M ≤ Fintype.card X) :
    (Finset.univ.filter (fun ω => attempt (e ω).1 = none)).card * M ≤ Fintype.card Ω := by
  have hc : (Finset.univ.filter (fun ω => attempt (e ω).1 = none)).card =
      Fintype.card Y * (Finset.univ.filter (fun x => attempt x = none)).card := by
    rw [Finset.card_filter, Finset.card_filter,
      Fintype.sum_equiv e _ (fun p => if attempt p.1 = none then 1 else (0 : ℕ))
        (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : attempt x = none <;> simp [hx]
  rw [hc, Nat.mul_assoc, Fintype.card_congr e, Fintype.card_prod, Nat.mul_comm (Fintype.card X)]
  exact Nat.mul_le_mul_left _ h

theorem Guarantee.prod [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
    {attempt : X → Option Z} {valid : Z → Prop} {M : ℕ}
    (h : Guarantee attempt valid M) (e : Ω ≃ X × Y) (hM : 2 ≤ M) :
    Guarantee (fun ω => attempt (e ω).1) valid M := by
  refine guarantee _ _ hM ?_ (rejections_prod e attempt ?_)
  · intro ω z hz
    exact h.correct (fun _ => (e ω).1) 1 z hz
  · have hc := h.counts 1
    rw [failed_prefixes, Fintype.card_fun, Fintype.card_fin, pow_one, pow_one, pow_one] at hc
    exact hc

end Restart

/-- Partition the perturbations by label, retaining every exchange choice. -/
def tapePartition {E : Type*} (p : E → Prop) [DecidablePred p] (N b A : ℕ) :
    AlgorithmTape E N b A ≃
      AlgorithmTape {e // p e} N b A × ({e // ¬ p e} → Fin (perturbRange N b)) :=
  ((Equiv.piEquivPiSubtypeProd p (fun _ => Fin (perturbRange N b))).prodCongr
    (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
          (Equiv.prodAssoc _ _ _).symm))

namespace LGraph

variable {V W E : Type*} (G : LGraph V E) (H : LGraph W E)
  {N b A : ℕ} {a : E → ℤ}

/-- Ignore perturbations of discarded labels and restore original labels on success. -/
def preprocessed (attempt : AlgorithmTape (G.Live H) N b A → Option (Finset (G.Live H)))
    (τ : AlgorithmTape E N b A) : Option (Finset E) :=
  G.restore H attempt (fun e => τ.1 e.val, τ.2)

variable {attempt : AlgorithmTape (G.Live H) N b A → Option (Finset (G.Live H))}

theorem preprocessed_exact
    (hex : ∀ ω I, attempt ω = some I →
      (G.restrict (G.embed H)).CommonOptimum (H.restrict (G.embed H)) (G.liveProfit H a) I)
    (τ : AlgorithmTape E N b A) {J : Finset E} (h : G.preprocessed H attempt τ = some J) :
    G.CommonOptimum H a J :=
  G.restore_exact H hex _ h

variable [Fintype E] [DecidableEq E] [DecidablePred (G.Active H)]

theorem preprocessed_rejections
    (h : (Finset.univ.filter (fun ω => attempt ω = none)).card * N ^ b ≤
      Fintype.card (AlgorithmTape (G.Live H) N b A)) :
    (Finset.univ.filter (fun τ => G.preprocessed H attempt τ = none)).card * N ^ b ≤
      Fintype.card (AlgorithmTape E N b A) :=
  Restart.rejections_prod (tapePartition (G.Active H) N b A) (G.restore H attempt)
    (G.restore_rejections H h)

theorem preprocessed_guarantee (hsize : 2 ≤ N) (hb : 0 < b) (h : Restart.Guarantee attempt
    ((G.restrict (G.embed H)).CommonOptimum (H.restrict (G.embed H)) (G.liveProfit H a))
    (N ^ b)) :
    Restart.Guarantee (G.preprocessed H attempt) (G.CommonOptimum H a) (N ^ b) :=
  (G.restore_guarantee H h).prod (tapePartition (G.Active H) N b A)
    (hsize.trans (Nat.le_pow hb))

end LGraph

end GraphicMI
