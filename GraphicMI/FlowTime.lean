module

public import GraphicMI.Exponent
public import GraphicMI.Polylog
public import GraphicMI.Encoding
public import GraphicMI.WordBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging flow calls to the original number of labels

The parameter m below counts original labels. The number of arcs I.m can
vary from call to call, even staying bounded while m tends to infinity.
-/

@[expose] public section

namespace GraphicMI

open Filter Topology MinCostFlow

/-- Size and magnitude promises for a single call in Theorem 6.
We allow a fixed multiplicative constant B in both graph size bounds.
The additive twos match the statement of the flow library. -/
def Fits (m : ℕ) (B : ℝ) (d : ℕ) (I : Instance) : Prop :=
  let X := (m : ℝ) + 2
  (I.n : ℝ) ≤ X * (B * Real.log X) ∧
  (I.m : ℝ) + 2 ≤ X * (B * Real.log X) ∧
  (I.maxCapacity : ℝ) + 2 ≤ X ^ d ∧ (I.maxCost : ℝ) + 2 ≤ X ^ d

private theorem log_bound {X : ℝ} {a d : ℕ} (ha : (a : ℝ) + 2 ≤ X ^ d) :
    Real.log ((a : ℝ) + 2) ≤ d * Real.log X := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) ha

private theorem charge {K C B p : ℝ} {m d : ℕ} {ε : ℕ → ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hε : ∀ k : ℕ, ((k : ℝ) + 2) ^ (1 + ε k) ≤ C * ((k : ℝ) + 2) ^ p)
    (hL : 1 ≤ Real.log ((m : ℝ) + 2)) (I : Instance) (hI : Fits m B d I) :
    timeBound K ε I ≤
      ((m : ℝ) + 2) ^ p * (((|K| + C * d ^ 2) * B ^ 2) * Real.log ((m : ℝ) + 2) ^ 4) := by
  let X := (m : ℝ) + 2
  let L := Real.log X
  have hx : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hq : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
  have hq0 : 0 ≤ B * L := zero_le_one.trans hq
  obtain ⟨hn, hm, hu, hc⟩ := hI
  have hpow : (X * (B * L)) ^ p ≤ X ^ p * (B * L) ^ 2 := by
    rw [Real.mul_rpow hx0 hq0]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0 _)
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hq hp'
  have hn' : (I.n : ℝ) ≤ X ^ p * (B * L) ^ 2 :=
    hn.trans ((Real.self_le_rpow_of_one_le (one_le_mul_of_one_le_of_one_le hx hq) hp).trans hpow)
  have hm' : ((I.m : ℝ) + 2) ^ (1 + ε I.m) ≤ C * (X ^ p * (B * L) ^ 2) :=
    (hε I.m).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (by positivity) hm (zero_le_one.trans hp)).trans hpow) hC0)
  have h₁ : K * I.n ≤ |K| * (X ^ p * (B * L) ^ 2) * L ^ 2 := by
    have h := mul_le_mul (le_abs_self K) hn' (Nat.cast_nonneg _) (abs_nonneg K)
    exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have h₂ :
      ((I.m : ℝ) + 2) ^ (1 + ε I.m) * Real.log ((I.maxCapacity : ℝ) + 2) *
        Real.log ((I.maxCost : ℝ) + 2) ≤
      C * (X ^ p * (B * L) ^ 2) * (d * L) * (d * L) := by
    have hu0 : 0 ≤ Real.log ((I.maxCapacity : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) I.maxCapacity])
    have hc0 : 0 ≤ Real.log ((I.maxCost : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) I.maxCost])
    exact mul_le_mul (mul_le_mul hm' (log_bound hu) hu0 (by positivity))
      (log_bound hc) hc0 (by positivity)
  refine (add_le_add h₁ h₂).trans_eq ?_
  change _ = X ^ p * (((|K| + C * (d : ℝ) ^ 2) * B ^ 2) * L ^ 4)
  ring

/-- Even after a fixed polylogarithmic multiplier, the solver budget is at
most (m+2)^(1+δ) for every fixed δ > 0 and all sufficiently large m,
uniformly over all calls. No monotonicity of ε is required. -/
theorem flow_time (K : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (B : ℝ) (hB : 1 ≤ B) (d k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ I : Instance, Fits m B d I →
      Real.log ((m : ℝ) + 2) ^ k * timeBound K ε I ≤ ((m : ℝ) + 2) ^ (1 + δ) := by
  let η := min (δ / 2) 1
  have hη : 0 < η := lt_min (by linarith) zero_lt_one
  have hsmall : 0 < δ - η := by linarith [show η ≤ δ / 2 from min_le_left _ _]
  obtain ⟨C, hC, hbound⟩ := uniform_exponent ε hε hη
  let D := (|K| + C * (d : ℝ) ^ 2) * B ^ 2
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 1),
    polylog_le_rpow D (k + 4) hsmall] with m hL hlog
  intro I hI
  let X := (m : ℝ) + 2
  change 1 ≤ Real.log X at hL
  have hx0 : 0 < X := by unfold X; positivity
  have h := charge (K := K) hC hB (by linarith : 1 ≤ 1 + η)
    (by linarith [show η ≤ 1 from min_le_right _ _]) hbound hL I hI
  calc
    _ ≤ Real.log X ^ k * (X ^ (1 + η) * (D * Real.log X ^ 4)) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hL) _)
    _ = X ^ (1 + η) * (D * Real.log X ^ (k + 4)) := by rw [pow_add]; ring
    _ ≤ X ^ (1 + η) * X ^ (δ - η) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = X ^ (1 + δ) := by rw [← Real.rpow_add hx0]; congr 1; ring

/-- All input parameters are polynomial in the number of original labels.
This uses only the size promises, including for a network with few arcs. -/
theorem parameters_of_fits (B : ℝ) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ I : Instance, Fits m B d I →
      I.n ≤ (m + 2) ^ (d + 2) ∧ I.m ≤ (m + 2) ^ (d + 2) ∧
      I.maxCapacity ≤ (m + 2) ^ (d + 2) ∧ I.maxCost ≤ (m + 2) ^ (d + 2) := by
  filter_upwards [polylog_le_rpow B 1 (δ := 1) one_pos] with m hm
  rw [pow_one, Real.rpow_one] at hm
  intro I hI
  obtain ⟨hn, he, hu, hc⟩ := hI
  let X := (m : ℝ) + 2
  have hx : 1 ≤ X := one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hsize : X * (B * Real.log X) ≤ X ^ (d + 2) := by
    calc
      _ ≤ X * X := mul_le_mul_of_nonneg_left hm (zero_le_one.trans hx)
      _ = X ^ 2 := (sq X).symm
      _ ≤ _ := pow_le_pow_right₀ hx (Nat.le_add_left 2 d)
  have hval := pow_le_pow_right₀ hx (Nat.le_add_right d 2)
  have nat_bound (a : ℕ) (h : (a : ℝ) ≤ X ^ (d + 2)) : a ≤ (m + 2) ^ (d + 2) := by
    unfold X at h
    exact_mod_cast h
  exact ⟨nat_bound _ (hn.trans hsize), nat_bound _ ((le_add_of_nonneg_right zero_le_two).trans
    (he.trans hsize)), nat_bound _ ((le_add_of_nonneg_right zero_le_two).trans (hu.trans hval)),
    nat_bound _ ((le_add_of_nonneg_right zero_le_two).trans (hc.trans hval))⟩

open WordRAM

/-- Theorem 6 on encoded inputs. One deterministic program works for every
choice of graph size constant, polynomial degree and exponent slack. The
multiplier with exponent k reserves time for polylogarithmically many calls. -/
def SparseFlowStatement : Prop :=
  ∃ (P : Program) (c : ℕ), P.IsDeterministic ∧
    (∀ I : Instance, I.IsValid → ∀ ω, ∃ out steps,
      RunsTo (wordSize c I.encode) P I.encode ω out steps ∧ I.IsCorrectAnswer out) ∧
    ∀ B : ℝ, 1 ≤ B → ∀ d : ℕ, ∃ W : ℕ, ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ I : Instance, I.IsValid → Fits m B d I →
        wordSize c I.encode ≤ W * (Nat.log 2 (m + 2) + 1) ∧
        ∀ ω, ∃ out steps,
          RunsTo (wordSize c I.encode) P I.encode ω out steps ∧ I.IsCorrectAnswer out ∧
          Real.log ((m : ℝ) + 2) ^ k * (steps : ℝ) ≤ ((m : ℝ) + 2) ^ (1 + δ)

theorem sparse_flow_of_flow (h : MinCostFlowStatement) : SparseFlowStatement := by
  obtain ⟨P, c, K, ε, det, lim, solve⟩ := h
  refine ⟨P, c, det, ?_, ?_⟩
  · intro I valid ω
    obtain ⟨out, steps, run, ans, _⟩ := solve I valid ω
    exact ⟨out, steps, run, ans⟩
  · intro B hB d
    refine ⟨c * (2 * (d + 2) + 16), ?_⟩
    intro k δ hδ
    filter_upwards [flow_time K ε lim B hB d k hδ, parameters_of_fits B d] with m hm hsize
    intro I valid fit
    obtain ⟨hn, he, hu, hc⟩ := hsize I fit
    refine ⟨word_bound c m (d + 2) I.encode (encoding_bound I valid _ hn he hu hc), ?_⟩
    intro ω
    obtain ⟨out, steps, run, ans, bound⟩ := solve I valid ω
    have hn : 0 ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ⟨out, steps, run, ans,
      (mul_le_mul_of_nonneg_left bound (pow_nonneg hn k)).trans (hm I fit)⟩

end GraphicMI
