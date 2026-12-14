module

public import GraphicMI.Ram.RawAlgorithm
public import GraphicMI.Ram.RawDecode

/-!
# Theorem 1 for an actual program on the two original edge lists

One execution includes compression, both graph constructions, all flow
calls and sampling, certificate extraction, verification of the two
forests, and every retry with periodic memory reclamation. The output
consists of three contiguous columns, in original edge order.
-/

@[expose] public section
namespace GraphicMI.Ram.Raw

open WordRAM MeasureTheory MinCostFlow
open scoped ENNReal

variable {m n r A N b e C γ H₀ M : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {a : Fin m → ℤ} {p : Program} {δ : ℝ}

/-- 'ys' carries the two signed prices as A minus the stored natural
number, followed by the indicator of the maximizing common forest. -/
structure Answer (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (A : ℕ) (ys : List ℕ) : Prop where
  length : ys.length = 3*m
  format : PriceLink.buffer A (some (decode m A ys)) = ys
  optimum : G.CommonOptimum H a (decode m A ys).forest
  split : PriceSplit G.Forest H.Forest a (decode m A ys).forest
    (decode m A ys).left (decode m A ys).right
  left : ∀ i, ((decode m A ys).left i).natAbs ≤ A
  right : ∀ i, ((decode m A ys).right i).natAbs ≤ A

theorem Valid.answer {x : Certified (Fin m)} (h : Valid G H a A x) :
    Answer G H a A (PriceLink.buffer A (some x)) := by
  constructor
  · exact buffer_length _ _
  · rw [h.decode_buffer]
  · rw [h.decode_buffer]; exact h.1.1
  · rw [h.decode_buffer]; exact h.1.2
  · rw [h.decode_buffer]; exact h.2.1
  · rw [h.decode_buffer]; exact h.2.2

structure RunsOn (p : Program) (γ H₀ M b A : ℕ) (G : LGraph (Fin n) (Fin m))
    (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (T risk : ℝ≥0∞) : Prop where
  width : wordSize γ (inputWords G H a (max m M) (b+1) A) ≤ H₀ * Ram.bits m
  exact : let xs := inputWords G H a (max m M) (b+1) A
    ∀ {ω ys t}, RunsTo (wordSize γ xs) p xs ω ys t → Answer G H a A ys
  halts : let xs := inputWords G H a (max m M) (b+1) A
    ∀ᵐ ω ∂coins, ∃ ys t, RunsTo (wordSize γ xs) p xs ω ys t
  expected : let xs := inputWords G H a (max m M) (b+1) A
    (∫⁻ ω, Repeat.runtime (wordSize γ xs) p xs ω ∂coins) ≤ T
  fast : let xs := inputWords G H a (max m M) (b+1) A
    coins {ω | T < Repeat.runtime (wordSize γ xs) p xs ω} ≤ risk

theorem Delivered.runsOn {T : ℝ≥0∞} (h : Delivered p γ H₀ (max m M) b A G H a T) :
    RunsOn p γ (H₀*Ram.bits M) M b A G H a T ((m^b:ℕ):ℝ≥0∞)⁻¹ := by
  obtain ⟨hw,hr⟩ := h
  refine ⟨hw.trans ?_,?_,hr.halts,hr.expected,hr.fast.trans ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (bits_max m M)
  · intro xs ω ys t hrun
    obtain ⟨x,hx,rfl⟩ := hr.correct hrun
    exact hx.answer
  · exact ENNReal.inv_le_inv.mpr
      (Nat.cast_le.mpr (Nat.pow_le_pow_left (le_max_left m M) b))

/-- Confidence, weight growth and endpoint growth are fixed first. The
same program and logarithmic word constant then work for every δ > 0 and
every input size, including zero and one. Names need only bound endpoints
actually used by the two graphs. -/
def Statement : Prop :=
  ∀ b e : ℕ, ∃ (p : Program) (γ H₀ M : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {m n r A : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
        (a : Fin m → ℤ), Names G m e → Names H m e → A ≤ (max m 2)^e →
        (∀ i, (a i).natAbs ≤ A) →
        RunsOn p γ H₀ M b A G H a (budget C m δ) ((m^b:ℕ):ℝ≥0∞)⁻¹

theorem algorithm (h : Uniform) : Statement := by
  intro b e
  obtain ⟨p,γ,H₀,M,hγ,hM,hs⟩ := padded h b e
  refine ⟨p,γ,H₀*Ram.bits M,M,hγ,hM,fun δ hδ => ?_⟩
  obtain ⟨C,hC,h⟩ := hs δ hδ
  exact ⟨C,hC,fun G H a hg hh hA ha => (h G H a hg hh hA ha).runsOn⟩

theorem algorithm_of_flow (h : MinCostFlowStatement) : Statement :=
  algorithm (uniform_of_flow h)

end GraphicMI.Ram.Raw
