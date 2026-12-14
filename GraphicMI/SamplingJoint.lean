module

public import GraphicMI.SamplingOverhead
public import GraphicMI.SamplingCompletion
public import GraphicMI.Ram.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Charging generated samples and flow calls on one sequential bit stream

The selected full tape extends the executed transcript. The receipt
charge for that tape is added at the same starting offset as the draw
cost and includes all rejected trials. Periodic clears use exactly the
parameters of `Ram.Charge`.
-/

@[expose] public section

namespace GraphicMI.Sampling
open MeasureTheory WordRAM
open scoped ENNReal

variable {Ω β : Type*} {f : Ω → Option β} {valid : β → Prop} {A : Attempt β}
  {N n b D : ℕ} {δ T : ℝ} {c : Cost} {cost : Ω → ℕ}

noncomputable def jointWork (A : Attempt β) (N D : ℕ) (draws : Cost)
    (tape : Bits → Ω) (cost : Ω → ℕ) :=
  A.block (Ram.block D) (((N:ℝ≥0∞)+2)^(Ram.degree D))
    (fun ω => (cost (tape ω) : ℝ≥0∞) + draws ω)

structure Joint (A : Attempt β) (f : Ω → Option β) (valid : β → Prop)
    (N b D : ℕ) (δ : ℝ) (draws : Cost) (tape : Bits → Ω) (cost : Ω → ℕ) : Prop where
  agrees : A.Agrees (f ∘ tape)
  exact : ∀ ω q x, A.read ω = some (q,some x) → valid x
  almostSure : ∀ᵐ ω ∂coins, ∃ j q x, ω ∈ A.pending j ∧
      A.read ((A.rest^[j]) ω) = some (q,some x) ∧ valid x
  measurable : Measurable (jointWork A N D draws tape cost)
  expected : (∫⁻ ω, jointWork A N D draws tape cost ω ∂coins) ≤
    ENNReal.ofReal (((N:ℝ)+2)^(1+δ))
  tail : coins {ω | ENNReal.ofReal (((N:ℝ)+2)^(1+δ)) < jointWork A N D draws tape cost ω} ≤
    ((N^b:ℕ):ℝ≥0∞)⁻¹

  withLocal : ∀ extra : Cost, Measurable extra →
    (∀ ω, extra ω ≤ ENNReal.ofReal (((N:ℝ)+2)^(1+δ/2))) →
    let total := jointWork A N D (fun ω => draws ω + extra ω) tape cost
    Measurable total ∧ (∫⁻ ω, total ω ∂coins) ≤ ENNReal.ofReal (((N:ℝ)+2)^(1+δ)) ∧
      coins {ω | ENNReal.ofReal (((N:ℝ)+2)^(1+δ)) < total ω} ≤ ((N^b:ℕ):ℝ≥0∞)⁻¹

theorem Attempt.block_mono (A : Attempt β) (k : ℕ) (C : ℝ≥0∞) {a b : Cost}
    (h : ∀ ω, a ω ≤ b ω) (ω : Bits) : A.block k C a ω ≤ A.block k C b ω := by
  apply add_le_add_left
  apply tsum_le_tsum
  intro i
  dsimp only
  by_cases hi : ω ∈ A.pending i
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    exact h _
  · rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]

theorem Allowance.ennreal (h : Allowance N b n δ) :
    let X := (N:ℝ)+2
    let T := ENNReal.ofReal (4*X^(1+δ/2))
    2*(T+50*n)+1 ≤ ENNReal.ofReal (X^(1+δ)) ∧
      T + (12*(cutoff n N b : ℝ≥0∞)+26)*n ≤ ENNReal.ofReal (X^(1+δ)) := by
  let t := 4*((N:ℝ)+2)^(1+δ/2)
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : 2*(t+50*n)+1 ≤ ((N:ℝ)+2)^(1+δ) := h.1
  have h2 : t + (12*(cutoff n N b:ℝ)+26)*n ≤ ((N:ℝ)+2)^(1+δ) := h.2
  have he := ENNReal.ofReal_le_ofReal h1
  have hp := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add ht (by positivity),ENNReal.ofReal_mul (show 0 ≤ (50:ℝ) by positivity)] at he
  rw [ENNReal.ofReal_add ht (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 12*(cutoff n N b:ℝ)+26 by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ (12:ℝ) by positivity)] at hp
  simpa [t] using And.intro he hp

variable [Nonempty Ω] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [Nonempty Ω] in
theorem measurable_work (A : Attempt β) (N D : ℕ) {draws : Cost} (hd : Measurable draws)
    {tape : Bits → Ω} (ht : Measurable tape) (cost : Ω → ℕ) :
    Measurable (jointWork A N D draws tape cost) := by
  have hm : Measurable (fun ω => (cost (tape ω) : ℝ≥0∞) + draws ω) :=
    ((measurable_of_finite (fun x => (cost x : ℝ≥0∞))).comp ht).add hd
  exact (Measurable.tsum fun i => (hm.comp (A.measurable_rest.iterate i)).indicator
    (A.measurable_pending i)).add (A.measurable_clear _ _)

theorem Estimate.joint (h : Estimate A valid c n (N^(b+1))) (hN : 2 ≤ N)
    (hs : Allowance N b n δ) (tape : Bits → Ω) (hx : A.Agrees (f ∘ tape))
    (hc : Ram.Charge f N (b+1) D T cost)
    (ht : T ≤ 3*((N:ℝ)+2)^(1+δ/2)) (hm : Measurable tape) :
    Joint A f valid N b D δ c tape cost := by
  let X := ((N:ℝ)+2)^(1+δ/2)
  have hX : 0 ≤ X := by unfold X; positivity
  let t := ENNReal.ofReal (4*X)
  let C := ((N:ℝ≥0∞)+2)^Ram.degree D
  have hq := h.high_probability hN (D := Ram.degree D) (C := C) le_rfl t
  let total := A.block (Ram.block D) C (fun ω => t+c ω)
  have he (extra : Cost) (he : Measurable extra) (hb : ∀ ω, extra ω ≤ ENNReal.ofReal X) :
      let time := jointWork A N D (fun ω => c ω + extra ω) tape cost
      Measurable time ∧ (∫⁻ ω, time ω ∂coins) ≤ ENNReal.ofReal (((N:ℝ)+2)^(1+δ)) ∧
        coins {ω | ENNReal.ofReal (((N:ℝ)+2)^(1+δ)) < time ω} ≤ ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
    have hdom (ω : Bits) : jointWork A N D (fun σ => c σ + extra σ) tape cost ω ≤ total ω := by
      apply A.block_mono
      intro σ
      have hcost : (cost (tape σ):ℝ≥0∞) ≤ ENNReal.ofReal (3*X) := by
        simpa [X] using ENNReal.ofReal_le_ofReal ((hc.1 (tape σ)).trans ht)
      dsimp only
      rw [add_comm (c σ),← add_assoc]
      refine add_le_add_left ((add_le_add hcost (hb σ)).trans_eq ?_) _
      rw [← ENNReal.ofReal_add (by positivity) hX,show 3*X+X=4*X by ring]
    refine ⟨measurable_work A N D (h.work.measurable.add he) hm cost,
      (lintegral_mono hdom).trans (hq.1.trans hs.ennreal.1),?_⟩
    exact (measure_mono fun ω hw => hs.ennreal.2.trans_lt (lt_of_lt_of_le hw (hdom ω))).trans hq.2
  have h₀ := he (fun _ => 0) measurable_const (fun _ => bot_le)
  simp only [add_zero] at h₀
  exact ⟨hx,h.correct,(h.restart t).1,h₀.1,h₀.2.1,h₀.2.2,he⟩

end GraphicMI.Sampling
