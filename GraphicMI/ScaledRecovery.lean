module

public import GraphicMI.PackingPrices
public import GraphicMI.Recovery
public import GraphicMI.PerturbationTrial
import Mathlib.Tactic.Linarith

/-!
# Last-candidate recovery for scaled routing

The price of the common unit bounds is charged once. Subtracting that
charge from the tilted optimum gives a comparison value for the same
two-state drift argument as in the unscaled case. This proves recovery
directly for the split choices and for the two-graph packing problem.
-/

@[expose] public section

namespace GraphicMI

variable {E X Ω : Type*} {k l : ℕ}

/-- The two state spaces contain forests. The candidates have one of two
forms, either a disjoint split or a single set routed in both graphs. -/
structure ScaledModel (E X : Type*) (k l : ℕ) where
  state₁ : Finset E → Prop
  state₂ : Finset E → Prop
  left : Finset X → Finset E
  right : Finset X → Finset E
  legal : Finset X → Prop
  valid : Finset X → Prop
  nonempty : ∃ I, legal I
  prices : ∀ (r : X → ℤ) (I : Finset X),
    (∀ J, legal J → (∑ e ∈ J, r e) ≤ ∑ e ∈ I, r e) →
    ∃ (u v : E → ℤ) (C : ℤ), (∀ e, 0 ≤ u e) ∧ (∀ e, 0 ≤ v e) ∧ 0 ≤ C ∧
      (∀ S T, state₁ S → state₂ T →
        (k : ℤ) * (∑ e ∈ S, u e) + (l : ℤ) * (∑ e ∈ T, v e) + C ≤ ∑ e ∈ I, r e) ∧
      ∀ F, valid F → (∑ e ∈ F, r e) ≤ (∑ e ∈ left F, u e) + (∑ e ∈ right F, v e) + C

namespace ScaledModel

section Models
variable {V W : Type*} [Fintype E] [DecidableEq E]

/-- Corollary 4, via the two packing matroids and the common box bounds. -/
def pair (G : LGraph V E) (H : LGraph W E) (k l : ℕ) : ScaledModel E E k l where
  state₁ := G.Forest
  state₂ := H.Forest
  left := id
  right := id
  legal I := G.Packing k I ∧ H.Packing l I
  valid _ := True
  nonempty := ⟨∅, G.packing_empty k, H.packing_empty l⟩
  prices r I h := by
    obtain ⟨u, v, z, hu, hv, hz, hdom, hup⟩ := G.pair_prices H k l r I
      (fun J h₁ h₂ => h J ⟨h₁, h₂⟩)
    refine ⟨u, v, ∑ e, z e, hu, hv, Finset.sum_nonneg (fun e _ => hz e), hup, ?_⟩
    intro F _
    have hF := Finset.sum_le_sum (s := F) fun e _ => hdom e
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hF
    exact hF.trans (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ F) (fun e _ _ => hz e)) _)

/-- The split problem, using disjointness even for infeasible candidates. -/
def split (G : LGraph V E) (k l : ℕ) : ScaledModel E (E ⊕ E) k l where
  state₁ := G.Forest
  state₂ := G.Forest
  left := Finset.toLeft
  right := Finset.toRight
  legal := ScaledSplit.Legal G k l
  valid F := Disjoint F.toLeft F.toRight
  nonempty := ⟨(∅ : Finset E).disjSum ∅,
    by simp only [ScaledSplit.Legal, Finset.toLeft_disjSum, Finset.toRight_disjSum]
       exact ⟨disjoint_bot_left, G.packing_empty k, G.packing_empty l⟩⟩
  prices r I h := by
    obtain ⟨u, v, z, hu, hv, hz, h₁, h₂, hup⟩ := ScaledSplit.prices G k l r I h
    refine ⟨u, v, ∑ e, z e, hu, hv, Finset.sum_nonneg (fun e _ => hz e), hup, ?_⟩
    intro F hd
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    have hf := add_le_add (Finset.sum_le_sum (s := F.toLeft) fun e _ => h₁ e)
      (Finset.sum_le_sum (s := F.toRight) fun e _ => h₂ e)
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (F.toLeft ∪ F.toRight)) (fun e _ _ => hz e)
    rw [Finset.sum_union hd] at hs
    simp only [Finset.sum_add_distrib] at hf
    omega

end Models

end ScaledModel

variable [Fintype Ω]

/-- Averaged equation (19) for nonnegative weights. -/
def ScaledUpdate (μ : Ω → ℝ) (α : ℝ) (t d : ℕ) (T F : ℕ → Ω → Finset E) : Prop :=
  ∀ u : E → ℤ, (∀ e, 0 ≤ u e) → ∀ s ≤ t,
    (1 - α) * (d * score μ u (T s)) + α * score μ u (F s) ≤ d * score μ u (T (s + 1))

namespace ScaledModel

private theorem expect_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f g : Ω → ℤ} (h : ∀ ω, f ω ≤ g ω) : mean μ f ≤ mean μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h ω)) (hμ ω)

private theorem expect_const {μ : Ω → ℝ} (hmass : ∑ ω, μ ω = 1) (c : ℤ) :
    mean μ (fun _ => c) = (c : ℝ) := by
  rw [mean, ← Finset.sum_mul, hmass, one_mul]

private theorem expect_add (μ : Ω → ℝ) (f g : Ω → ℤ) :
    mean μ (fun ω => f ω + g ω) = mean μ f + mean μ g := by
  simp only [mean, Int.cast_add, mul_add, Finset.sum_add_distrib]

private theorem expect_scale (μ : Ω → ℝ) (d : ℕ) (f : Ω → ℤ) :
    mean μ (fun ω => (d : ℤ) * f ω) = d * mean μ f := by
  simp only [mean, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_left_comm]

private theorem expect_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f : Ω → ℤ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ mean μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (Int.cast_nonneg (h ω))

variable [Fintype X] [DecidableEq X] (P : ScaledModel E X k l)

/-- Recovery for a fixed isolated objective. Both sides use the same
step α, even for an odd split where k and l differ. -/
theorem recovery (w : X → ℤ) (I : Finset X) (hI : P.legal I)
    (hunique : ∀ J, P.legal J → J ≠ I → (∑ e ∈ J, w e) < ∑ e ∈ I, w e)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (t : ℕ)
    (T₁ T₂ : ℕ → Ω → Finset E) (F : ℕ → Ω → Finset X)
    (hstates : ∀ s ≤ t + 1, ∀ ω, P.state₁ (T₁ s ω) ∧ P.state₂ (T₂ s ω))
    (hcand : ∀ s ≤ t, ∀ ω, P.valid (F s ω) ∧ ∀ J, P.legal J →
      (∑ e ∈ J, w e) ≤ ∑ e ∈ F s ω, w e)
    (h₁ : ScaledUpdate μ α t k T₁ (fun s ω => P.left (F s ω)))
    (h₂ : ScaledUpdate μ α t l T₂ (fun s ω => P.right (F s ω))) :
    α * mean μ (fun ω => if F t ω = I then 0 else 1) ≤
      (Fintype.card X : ℝ) * ((1 - α) ^ (t + 1) * ((∑ e ∈ I, w e : ℤ) : ℝ)) := by
  let err (e : X) (s : ℕ) := mean μ fun ω => mismatch I (F s ω) e
  have per_label (e : X) :
      α * err e t ≤ (1 - α) ^ (t + 1) * ((∑ x ∈ I, w x : ℤ) : ℝ) := by
    let r := tilt w I e
    obtain ⟨u, v, C, hu, hv, hC, hup, hdom⟩ := P.prices r I
      (fun _ hJ => tilt_optimal e hunique hJ)
    let A := (∑ x ∈ I, r x) - C
    have upper (s : ℕ) (hs : s ≤ t + 1) :
        k * score μ u (T₁ s) + l * score μ v (T₂ s) ≤ (A : ℝ) := by
      rw [score, score, ← expect_scale, ← expect_scale, ← expect_add, ← expect_const hmass A]
      exact expect_mono hμ fun ω => le_sub_iff_add_le.mpr
        (hup _ _ (hstates s hs ω).1 (hstates s hs ω).2)
    have lower (s : ℕ) (hs : s ≤ t) :
        (A : ℝ) + err e s ≤ score μ u (fun ω => P.left (F s ω)) +
          score μ v (fun ω => P.right (F s ω)) := by
      unfold err score
      rw [← expect_const hmass A, ← expect_add, ← expect_add]
      apply expect_mono hμ
      intro ω
      have hd := (tilt_candidate e ((hcand s hs ω).2 I hI)).trans (hdom _ (hcand s hs ω).1)
      dsimp only [A, r]
      omega
    have initial : 0 ≤ k * score μ u (T₁ 0) + l * score μ v (T₂ 0) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg k)
        (expect_nonneg hμ fun _ => Finset.sum_nonneg fun x _ => hu x))
        (mul_nonneg (Nat.cast_nonneg l)
          (expect_nonneg hμ fun _ => Finset.sum_nonneg fun x _ => hv x))
    have drift := lastCandidate _ _ _ _ (err e) A α t hα hα1 upper initial
      (fun _ _ => expect_nonneg hμ fun _ => mismatch_nonneg _ _ _) lower
      (h₁ u hu) (h₂ v hv)
    have hle : A ≤ ∑ x ∈ I, w x :=
      (sub_le_self _ hC).trans (sum_tilt_self_le w I e)
    exact drift.trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hle)
      (pow_nonneg (sub_nonneg.mpr hα1) _))
  have union_bound : mean μ (fun ω => if F t ω = I then 0 else 1) ≤ ∑ e, err e t := by
    calc
      _ ≤ mean μ (fun ω => ∑ e, mismatch I (F t ω) e) := by
        apply expect_mono hμ
        intro ω
        split
        · exact Finset.sum_nonneg fun e _ => mismatch_nonneg _ _ e
        · exact one_le_sum_mismatch ‹F t ω ≠ I›
      _ = _ := by
        simp only [mean, err, Int.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left union_bound hα.le).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun e _ => per_label e)

end ScaledModel
end GraphicMI
