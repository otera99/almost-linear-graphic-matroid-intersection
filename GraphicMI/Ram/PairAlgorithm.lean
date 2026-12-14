module

public import GraphicMI.Ram.PairResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corollary 4 on the original input columns

A fixed Word-RAM procedure normalizes the input, runs the scaled pair
algorithm, verifies and publishes two partitions, and retries on
rejection. The padding constant is independent of the exponent slack.
The interface permits loops, parallel edges and signed integer profits. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM MeasureTheory MinCostFlow Filter
open scoped ENNReal

variable {m n r k l M N b A d C γ H₀ : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {a : Fin m → ℤ} {p : Program} {δ : ℝ}

theorem bits_double (m : ℕ) : Ram.bits (2*m) ≤ 2 * Ram.bits m := by
  have h : m+2 < 2^Ram.bits m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have ht : 2*m+2 < 2^(Ram.bits m+1) := by rw [pow_succ]; omega
  have hi := Nat.log_lt_of_lt_pow (by omega : 2*m+2 ≠ 0) ht
  have hb : 1 ≤ Ram.bits m := Nat.succ_pos _
  change Nat.log 2 (2*m+2)+1 ≤ 2*Ram.bits m
  omega

theorem budget_double (C m : ℕ) (hδ : 0 < δ) :
    Raw.budget C (2*m) δ ≤ Raw.budget (C * (⌈(2:ℝ)^(1+δ)⌉₊+1)) m δ := by
  apply ENNReal.ofReal_le_ofReal
  have hm : ((2*m:ℕ):ℝ)+2 ≤ 2*((m:ℝ)+2) := by push_cast; linarith
  have he : (2:ℝ)^(1+δ) ≤ ((⌈(2:ℝ)^(1+δ)⌉₊+1:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  calc
    _ ≤ (C:ℝ)*(2*((m:ℝ)+2))^(1+δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,Nat.cast_mul]
      gcongr

def words (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (M b A k l : ℕ) :=
  inputWords G H a (max (2*m) M) (b+2) (max 1 A) k l

structure RunsOn (p : Program) (γ H₀ M b A k l : ℕ)
    (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (T risk : ℝ≥0∞) : Prop where
  width : wordSize γ (words G H a M b A k l) ≤ H₀ * Ram.bits m
  exact : let xs := words G H a M b A k l
    ∀ {ω ys t}, RunsTo (wordSize γ xs) p xs ω ys t → Answer G H a k l ys
  halts : let xs := words G H a M b A k l
    ∀ᵐ ω ∂coins, ∃ ys t, RunsTo (wordSize γ xs) p xs ω ys t
  expected : let xs := words G H a M b A k l
    (∫⁻ ω, Repeat.runtime (wordSize γ xs) p xs ω ∂coins) ≤ T
  fast : let xs := words G H a M b A k l
    coins {ω | T < Repeat.runtime (wordSize γ xs) p xs ω} ≤ risk

theorem Delivered.runsOn {T : ℝ≥0∞}
    (h : Delivered p γ H₀ (max (2*m) M) b (max 1 A) k l G H a T) :
    RunsOn p γ (H₀*Ram.bits M*2) M b A k l G H a T ((m^b:ℕ):ℝ≥0∞)⁻¹ := by
  obtain ⟨hw,hr⟩ := h
  refine ⟨hw.trans ?_,?_,hr.halts,hr.expected,hr.fast.trans ?_⟩
  · rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Raw.bits_max (2*m) M).trans (Nat.mul_le_mul_left _ (bits_double m)))
  · intro xs ω ys t hrun
    obtain ⟨x,hx,rfl⟩ := hr.correct hrun
    exact answer x hx
  · exact ENNReal.inv_le_inv.mpr
      (Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega : m ≤ max (2*m) M) b))

def Statement : Prop :=
  ∀ b d : ℕ, ∃ (p : Program) (γ H₀ M : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {m n r A k l : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
        (a : Fin m → ℤ), Raw.Names G m d → Raw.Names H m d → A ≤ (max m 2)^d →
        (∀ i, (a i).natAbs ≤ A) → 0 < k → 0 < l → k ≤ m → l ≤ m →
        RunsOn p γ H₀ M b A k l G H a (Raw.budget C m δ) ((m^b:ℕ):ℝ≥0∞)⁻¹

theorem algorithm (h : PackingBudget.Uniform) : Statement := by
  intro b d
  obtain ⟨p,γ,H₀,hγ,hs⟩ := eventually h b d
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hs 1 one_pos)
  let M' := max M 2
  refine ⟨p,γ,H₀*Ram.bits M'*2,M',hγ,le_max_right _ _,fun δ hδ => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs δ hδ)
  let N' := max N M'
  refine ⟨(N'+2)^2*(⌈(2:ℝ)^(1+δ)⌉₊+1),Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _),?_⟩
  intro m n r A k l G H a hG hH hA ha hk hl hk' hl'
  have hrun : AtSize p γ H₀ b d (max (2*m) M') (if N' ≤ 2*m then δ else 1) := by
    split
    next h => exact hN _ ((le_max_left N M').trans (h.trans (le_max_left _ _)))
    next => exact hM _ ((le_max_left M 2).trans (le_max_right _ _))
  have hm : m ≤ max (2*m) M' := by omega
  have ha' : max 1 A ≤ (max (2*m) M')^d :=
    max_le (Nat.one_le_pow _ _ (by omega))
      (hA.trans (Nat.pow_le_pow_left (show max m 2 ≤ max (2*m) M' by unfold M'; omega) d))
  obtain ⟨hw,hb⟩ := hrun G H a (le_max_left _ _) (hG.mono hm) (hH.mono hm)
    hk hl hk' hl' ha' (le_max_left _ _) (fun i => (ha i).trans (le_max_right _ _))
  have ht := (Raw.limit_le (m := 2*m) (le_max_right N M') hδ).trans (budget_double _ m hδ)
  apply Delivered.runsOn
  exact ⟨hw,hb.mono ht ht le_rfl⟩

theorem algorithm_of_flow (h : MinCostFlowStatement) : Statement :=
  algorithm (PackingBudget.uniform (ForestRound.uniform
    (Reduction.solver_of_circulation (circulation_of_flow h))))

end GraphicMI.Ram.PairEntry
