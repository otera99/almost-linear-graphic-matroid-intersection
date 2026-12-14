module

public import GraphicMI.Ram.PriceSampleLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform host constants for the ordinary trial. This accounts for
all the local work in the sampled procedure, with argument evaluation
by the caller charged separately. The expected sampling allowance is
included in the deterministic bound stated in Ready.sample. -/

@[expose] public section
namespace GraphicMI.Ram.PriceLink
open WordRAM CentroidRoots TrialSetup TrialDraw Sampling FlowDriver Filter MinCostFlow

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1700000

def exponent (D D' e : ℕ) := max (max D D') (max 19 e)
def factor (D D' b e : ℕ) := scale (exponent D D' e) + 2*b + e + 20

structure Ready (Q Q' : Program) (c D c' D' N b e ℓ W : ℕ) (δ : ℝ) : Prop where
  allow : Reduction.Allowance Q c D N b e (ℓ+1) δ
  price : PriceOrder.Allowance Q' c' D' N b e (ℓ+1) δ
  low : (scale (exponent D D' e)+1)*Ram.bits N ≤ W
  high : W ≤ Ram.bits N / 4000 * Ram.bits N
  setup : TrialParams.width N b e ≤ W
  word : (6+exponent D D' e+1)*Ram.bits N ≤ W
  horizon : ∀ A ≤ N^e, max (trialRounds N b A) (scaledRounds N b A) ≤ (N+2)^4
  rounds : ∀ A ≤ N^e, (trialRounds N b A : ℝ) ≤ Real.log ((N : ℝ)+2)^3
  large : 809 ≤ Real.log ((N : ℝ)+2)
  slack : 400*Real.log ((N : ℝ)+2)^(ℓ+4) ≤ ((N : ℝ)+2)^δ

def Uniform : Prop :=
  ∃ Q Q' : Program, Q.IsDeterministic ∧ Q'.IsDeterministic ∧ ∃ c c' : ℕ,
    ∀ b e : ℕ, ∃ D D' : ℕ, ∀ ℓ H : ℕ, factor D D' b e ≤ H →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ W : ℕ,
      factor D D' b e * Ram.bits N ≤ W → W ≤ H * Ram.bits N →
      Ready Q Q' c D c' D' N b e ℓ W δ

theorem uniform (h : Reduction.Solver) (h' : PriceOrder.Solver) : Uniform := by
  obtain ⟨Q,hQ,c,hs⟩ := h
  obtain ⟨Q',hQ',c',hs'⟩ := h'
  refine ⟨Q,Q',hQ,hQ',c,c',fun b e => ?_⟩
  obtain ⟨D,hD⟩ := hs b e
  obtain ⟨D',hD'⟩ := hs' b e
  refine ⟨D,D',fun ℓ H _ δ hδ => ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hD (ℓ+1) δ hδ,hD' (ℓ+1) δ hδ,host_limit H,
    ForestRound.rounds_small b e,trialRounds_eventually b e,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 809),
    polylog_le_rpow 400 (ℓ+4) hδ] with N ha hp hl hn hr hg hb
  intro W hlo hhi
  refine ⟨ha,hp,(Nat.mul_le_mul_right _ (by unfold factor; omega)).trans hlo,
    hhi.trans hl,?_,(Nat.mul_le_mul_right _ (by unfold factor scale; omega)).trans hlo,
    hn,hr,hg,hb⟩
  exact (Nat.mul_le_mul (by unfold factor; omega : 2*b+e+20 ≤ factor D D' b e)
    (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right N 2)))).trans hlo

theorem uniform_of_flow (h : MinCostFlowStatement) : Uniform :=
  uniform (Reduction.solver_of_circulation (circulation_of_flow h)) (PriceOrder.solver_of_flow h)

variable {M m n r N b A W j e ℓ D D' c c' f : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {p Q Q' : Program}
    (h : Ready Q Q' c D c' D' N b e ℓ W δ)

def allowance (m N b A t : ℕ) :=
  pairTime m+t+100+50*(m+1+(ordinaryCount N b A+1))

include h

theorem Ready.add {t : ℕ} (hA : A ≤ N^e)
    (ht : Real.log ((N : ℝ)+2)^(ℓ+1)*(t : ℝ) ≤ 808*(m+1 : ℝ)*((N : ℝ)+2)^δ) :
    Real.log ((N : ℝ)+2)^ℓ*(allowance m N b A t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  let L := Real.log ((N : ℝ)+2)
  have hl : 809 ≤ L := h.large
  have hp : 1 ≤ L^3 := one_le_pow₀ (by linarith)
  have h₀ : 0 < L := by linarith
  have hc : (ordinaryCount N b A : ℝ) ≤ 2 * L^3 := by
    have hz := trialRounds_pos (by have := h.allow.1; omega : 0 < N) b A
    rw [ordinaryCount,Nat.sub_add_cancel hz]
    push_cast
    linarith [show (trialRounds N b A : ℝ) ≤ L^3 from h.rounds A hA]
  have hm : (allowance m N b A t : ℝ) ≤ t + (m+1 : ℝ)*(400*L^3) := by
    unfold allowance pairTime
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hu : L^(ℓ+1)*(allowance m N b A t : ℝ) ≤ 809*(m+1 : ℝ)*((N : ℝ)+2)^δ := by
    calc
      _ ≤ L^(ℓ+1)*((t : ℝ)+(m+1 : ℝ)*(400*L^3)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = L^(ℓ+1)*(t : ℝ)+(m+1 : ℝ)*(400*L^(ℓ+4)) := by ring
      _ ≤ 808*(m+1 : ℝ)*((N : ℝ)+2)^δ+(m+1 : ℝ)*((N : ℝ)+2)^δ :=
        add_le_add ht (mul_le_mul_of_nonneg_left h.slack (by positivity))
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 809)).mp
  change 809*(L^ℓ*_) ≤ _
  calc
    _ ≤ L*(L^ℓ*(allowance m N b A t : ℝ)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = L^(ℓ+1)*(allowance m N b A t : ℝ) := by ring
    _ ≤ _ := hu.trans_eq (by ring)

theorem Ready.sample (X : Source G N) (Y : Source H N) (v : Ptr) (u : TrialAddr)
    (w : Fin M → ℤ) (id : Fin m → Fin M)
    (hp : p.HasAt f (sampleCode Q Q' c c' f))
    (hQ : Q.IsDeterministic) (hQ' : Q'.IsDeterministic) (hb : 0 < b)
    (hA : A ≤ N^e) (ha : ∀ i, (w i).natAbs ≤ A)
    (hj : j ≤ (N+2)^4) (hv : v.Valid m W)
    (hslots : v.base+m+ordinaryCount N b A < 2^W)
    (hstart : u.start ≤ frontier N (exponent D D' e) j) :
    let hr := (widths h.allow.1 h.setup).2.1
    let hc := (widths h.allow.1 h.setup).2.2
    let L := ordinarySampler (Equiv.refl (Fin m)) hr A hc
    let bill := arrays (Equiv.refl (Fin m)) hr hc (classBudget_pos _) (ordinaryCount N b A)
    let solve := PriceOrder.ordinary (w ∘ id) X Y (prog Q c) (scale D+4) b A
    Estimate (Attempt.fixed L solve) (Certified.Valid G H (w ∘ id)) bill
      (m+1+(ordinaryCount N b A+1)) (N^b) ∧
    ∃ t : ℕ, (∀ τ, SampleRun X Y v u w id τ W (exponent D D' e) j p f (solve τ) t hr hc) ∧
      Real.log ((N : ℝ)+2)^ℓ*(allowance m N b A t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro hr hc L bill solve
  have hbound := ForestRound.count_le h.allow.1 hj
    ((Nat.sub_le (trialRounds N b A) 1).trans ((le_max_left _ _).trans (h.horizon A hA)))
  obtain ⟨t,ht,hbill⟩ := uniform_sample X Y v u w id hp hQ hQ' h.allow h.price hA ha
    (d := exponent D D' e) (by unfold exponent; omega) (by unfold exponent; omega)
    (by unfold exponent; omega) (by unfold exponent; omega)
    h.word hbound h.low h.high h.setup hv hslots hstart hr hc
  exact ⟨sample_estimate X Y w id _ _ h.allow.1 hb ha hr hc,t,ht,h.add hA hbill⟩

end GraphicMI.Ram.PriceLink
