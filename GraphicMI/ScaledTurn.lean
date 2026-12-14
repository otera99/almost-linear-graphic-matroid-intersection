module

public import GraphicMI.ScaledAlgorithm
public import GraphicMI.Network
public import GraphicMI.RoundAlgorithm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Assembling scaled rounds

The projections of a uniform draw from a product alphabet are uniform.
Together with the verified updates for the two decoded flows this supplies
the transition inequalities in a scaled trial.
-/

@[expose] public section

namespace GraphicMI

variable {E X V W : Type*} [DecidableEq E] {k l N : ℕ}
  {G : LGraph V E} {H : LGraph W E} {P : ScaledModel E X k l} {w : X → ℤ}

abbrev ScaledState (G : LGraph V E) (H : LGraph W E) :=
  {T : Finset E // G.SpanningForest T} × {T : Finset E // H.SpanningForest T}

structure ScaledTurn (P : ScaledModel E X k l) (w : X → ℤ) (N : ℕ) (s : ScaledState G H) where
  candidate : Finset X
  upper : P.valid candidate ∧ ∀ J, P.legal J → (∑ e ∈ J, w e) ≤ ∑ e ∈ candidate, w e
  next₁ : Fin (2 * k * classBudget N) → {T : Finset E // G.SpanningForest T}
  next₂ : Fin (2 * l * classBudget N) → {T : Finset E // H.SpanningForest T}
  drift₁ : ∀ e, (1 - scaledStep N) * (k * (edgeIndicator s.1.val e : ℝ)) +
      scaledStep N * (edgeIndicator (P.left candidate) e : ℝ) ≤
      k * mean (fun _ => 1 / ((2 * k * classBudget N : ℕ) : ℝ))
        (fun i => edgeIndicator (next₁ i).val e)
  drift₂ : ∀ e, (1 - scaledStep N) * (l * (edgeIndicator s.2.val e : ℝ)) +
      scaledStep N * (edgeIndicator (P.right candidate) e : ℝ) ≤
      l * mean (fun _ => 1 / ((2 * l * classBudget N : ℕ) : ℝ))
        (fun i => edgeIndicator (next₂ i).val e)

namespace ScaledTurn

omit [DecidableEq E] in
private theorem mean_left {m n : ℕ} (hn : 0 < n) (f : Fin m → ℤ) :
    mean (fun _ => 1 / ((m * n : ℕ) : ℝ))
        (fun j : Fin (m * n) => f (finProdFinEquiv.symm j).1) =
      mean (fun _ => 1 / (m : ℝ)) f := by
  have hp : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [mean, mean, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  field_simp

omit [DecidableEq E] in
private theorem mean_right {m n : ℕ} (hm : 0 < m) (f : Fin n → ℤ) :
    mean (fun _ => 1 / ((m * n : ℕ) : ℝ))
        (fun j : Fin (m * n) => f (finProdFinEquiv.symm j).2) =
      mean (fun _ => 1 / (n : ℝ)) f := by
  have hp : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [mean, mean, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  field_simp

noncomputable def plan [Fintype E] (hk : 0 < k) (hl : 0 < l)
    (states : ∀ s : ScaledState G H, P.state₁ s.1.val ∧ P.state₂ s.2.val)
    (turn : ∀ s : ScaledState G H, ScaledTurn P w N s) :
    ScaledPlan P (ScaledState G H) w (scaledStep N) (scaledAlphabet k l N) where
  init := (⟨G.start, G.start_spanning⟩, ⟨H.start, H.start_spanning⟩)
  left s := s.1.val
  right s := s.2.val
  candidate s := (turn s).candidate
  next s j := ((turn s).next₁ (finProdFinEquiv.symm j).1,
    (turn s).next₂ (finProdFinEquiv.symm j).2)
  states := states
  upper s := (turn s).upper
  update₁ s e := by
    have hn := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hl) (classBudget_pos N)
    exact ((turn s).drift₁ e).trans_eq (congrArg (fun z : ℝ => (k : ℝ) * z)
      (mean_left hn (fun i => edgeIndicator ((turn s).next₁ i).val e)).symm)
  update₂ s e := by
    have hm := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) (classBudget_pos N)
    exact ((turn s).drift₂ e).trans_eq (congrArg (fun z : ℝ => (l : ℝ) * z)
      (mean_right hm (fun i => edgeIndicator ((turn s).next₂ i).val e)).symm)

variable {O D O' D' R R' : Type*} [Fintype E]
  [Fintype O] [Fintype D] [Fintype O'] [Fintype D']
  [DecidableEq O] [DecidableEq D] [DecidableEq O'] [DecidableEq D']
  {L : Gates E O D} {L' : Gates E O' D'} {A : L.Realization G} {B : L'.Realization H}

/-- Any pair of candidate routings can be used, regardless of which
minimum-cost circulation provided them. -/
noncomputable def of_routes (hk : 0 < k) (hl : 0 < l) {s : ScaledState G H}
    (U : Gates.Layout R A s.1.val (classBudget N))
    (U' : Gates.Layout R' B s.2.val (classBudget N))
    (F : Finset X) (hF : P.valid F ∧ ∀ J, P.legal J → (∑ e ∈ J, w e) ≤ ∑ e ∈ F, w e)
    {M : ℕ} {f : Gates.Arc E O D → ℕ} {f' : Gates.Arc E O' D' → ℕ}
    (hf : (L.network k M).Routes (P.left F) f) (hf' : (L'.network l M).Routes (P.right F) f') :
    ScaledTurn P w N s := by
  have h₁ := U.scaledNext_spec s.1.property hf hk (classBudget_pos N)
  have h₂ := U'.scaledNext_spec s.2.property hf' hl (classBudget_pos N)
  refine ⟨F, hF, fun i => ⟨U.scaledNext (P.left F) f hk i, h₁.1 i⟩,
    fun i => ⟨U'.scaledNext (P.right F) f' hl i, h₂.1 i⟩, ?_, ?_⟩
  · simpa only [scaledStep, Nat.cast_mul, Nat.cast_ofNat] using h₁.2
  · simpa only [scaledStep, Nat.cast_mul, Nat.cast_ofNat] using h₂.2

end ScaledTurn
end GraphicMI
