module

public import GraphicMI.Ram.Clear
public import GraphicMI.ClearCost
public import GraphicMI.FlowBatch
import Mathlib.Tactic.Linarith

/-! A block reserves fresh memory for all calls. Only a complete block
of rejections incurs a full clear. -/

@[expose] public section
namespace GraphicMI.Ram
open Filter Topology WordRAM MeasureTheory Restart
open scoped ENNReal

def degree (D : ℕ) := 1 + D*2 + 5

def block (D : ℕ) := 2 * degree D + 1

theorem block_fits (b d D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ N^d, block D * (trialRounds N b A + 1) + 2 ≤ (N+2)^1 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [trialRounds_eventually b d,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow (2 * block D + 2) 3 (δ := 1) one_pos] with N h hl hpoly
  intro A ha
  rw [Real.rpow_one] at hpoly
  rw [pow_one]
  have h1 : 1 ≤ Real.log ((N : ℝ) + 2)^3 := one_le_pow₀ hl
  have h2 := mul_le_mul_of_nonneg_left (h A ha) (Nat.cast_nonneg (α := ℝ) (block D))
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (block D))
  have h4 : (block D : ℝ) * (trialRounds N b A + 1 : ℝ) + 2 ≤ N + (2 : ℝ) := by
    linarith
  exact_mod_cast h4

theorem clear_block {D N j w base top a h : ℕ} {p : Program} {ω : ℕ → Bool}
    {st : State} (hr : base ≠ top) (hw : 1 < 2^w) (ha : st.regs base = a)
    (hh : st.regs top = h) (hle : a ≤ h) (hfit : h < 2^w) (hz : ZeroFrom st.mem h)
    (hj : j ≤ (N+2)^1) (hfr : h ≤ frontier N D j) :
    ∃ st' t, Runs w p ω (clearHeap base top) st .normal st' t ∧
      t ≤ (N+2)^(degree D) ∧ st'.regs = Function.update st.regs top a ∧
      st'.pos = st.pos ∧ (∀ i < a, st'.mem i = st.mem i) ∧ ZeroFrom st'.mem a := by
  have he : a + (h-a) = h := Nat.add_sub_of_le hle
  obtain ⟨z,run,regs,pos,mem,zero⟩ := clearHeap_correct (p := p) (ω := ω)
    (n := h-a) hr hw ha (by rwa [he]) (by rwa [he]) (by rwa [he])
  exact ⟨z,_,run,le_trans (by omega) (frontier_poly N D j 1 hj),regs,pos,mem,zero⟩

/-- The accounting upper bound charged on a sequence of independent
trials with price and circulation charges `cost`. -/
noncomputable def billed {Ω X : Type*} (f : Ω → Option X) (N D : ℕ)
    (cost : Ω → ℕ) : (ℕ → Ω) → ℝ≥0∞ :=
  blockCost f (block D) (((N : ℝ≥0∞) + 2)^(degree D)) (fun x => cost x)

def Charge {Ω X : Type*} [Nonempty Ω] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (f : Ω → Option X) (N b D : ℕ) (T : ℝ) (cost : Ω → ℕ) : Prop :=
  (∀ x, (cost x : ℝ) ≤ T) ∧
  (∫⁻ τ, billed f N D cost τ ∂iid (uniform Ω)) ≤ 2 * ENNReal.ofReal T + 1 ∧
  iid (uniform Ω) {τ | ENNReal.ofReal T < billed f N D cost τ} ≤
    ((N ^ b : ℕ) : ℝ≥0∞)⁻¹

theorem charge {Ω X : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Nonempty Ω] {f : Ω → Option X} {valid : X → Prop} {N b D : ℕ}
    (h : Guarantee f valid (N ^ b)) (hN : 2 ≤ N) (hb : 0 < b)
    {T : ℝ} {cost : Ω → ℕ} (ht : ∀ x, (cost x : ℝ) ≤ T) :
    Charge f N b D T cost := by
  refine ⟨ht,h.polynomialClear_bounded (D := degree D) hN hb le_rfl ?_⟩
  intro x
  simpa using ENNReal.ofReal_le_ofReal (ht x)

end GraphicMI.Ram
