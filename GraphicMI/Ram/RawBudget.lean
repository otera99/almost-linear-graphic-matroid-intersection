module

public import GraphicMI.Ram.PriceSampleGuarantee
public import GraphicMI.Ram.RawLaunch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Address and time budgets around the ordinary trial, including the
normalization of both edge lists and merging prices in original order. -/

@[expose] public section

namespace GraphicMI.Ram.Raw
open WordRAM CentroidRoots TrialDraw TrialSetup Filter FlowDriver MinCostFlow
open PriceLink (exponent)

def extra (m c b W : ℕ) := launchCost m c b W + 150*m + 8000

def multiplier (b H : ℕ) := 50000 + 100*H + 20*b

structure Ready (Q Q' : Program) (c D c' D' N b e ℓ W : ℕ) (δ : ℝ) : Prop where
  trial : PriceLink.Ready Q Q' c D c' D' N b e (ℓ+1) W δ
  slack : ∀ m C : ℕ, m ≤ N → C ≤ m →
    Real.log ((N : ℝ)+2)^(ℓ+1)*(extra m C b W : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ

variable {Q Q' : Program} {m C c D c' D' N b e ℓ W A j H : ℕ} {δ : ℝ} {x : Addr}

theorem extra_le (hm : m ≤ N) (hc : C ≤ m) (hw : W ≤ H * Ram.bits N) :
    extra m C b W ≤ multiplier b H * Ram.bits N * (m+1) := by
  have hz : 1 ≤ Ram.bits N := Nat.succ_pos _
  have hn : N+2 < 2^Ram.bits N := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hv : C+C < 2^(Ram.bits N+1) := by rw [pow_succ]; omega
  have hcl : Nat.clog 2 (C+C) ≤ 2 * Ram.bits N := (Nat.clog_le_of_le_pow hv.le).trans (by omega)
  have hlg : Nat.log 2 (2*C) ≤ 2 * Ram.bits N := by
    by_cases hz' : C = 0
    · simp [hz']
    rw [two_mul]
    exact (Nat.log_lt_of_lt_pow (by omega) hv).le.trans (by omega)
  have he := Nat.mul_le_mul (show 1884*C ≤ 1884*m by omega) hcl
  have hf := Nat.mul_le_mul (show 90*C ≤ 90*m by omega) hlg
  have hk : extra m C b W ≤ 50000*Ram.bits N*(m+1) + 100*H*Ram.bits N + 20*b*Ram.bits N := by
    unfold extra launchCost TrialParams.time Normalize.total Normalize.time Boot.bound Compact.bound
    nlinarith [Nat.mul_le_mul_left m hz,Nat.mul_le_mul_left b hz]
  refine hk.trans ?_
  unfold multiplier
  nlinarith [Nat.zero_le (H*Ram.bits N*m),Nat.zero_le (b*Ram.bits N*m)]

theorem slack_eventually (b H ℓ : ℕ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ W ≤ H * Ram.bits N, ∀ m C : ℕ, m ≤ N → C ≤ m →
      Real.log ((N : ℝ)+2)^(ℓ+1)*(extra m C b W : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow (3*multiplier b H) (ℓ+2) hδ] with N hg hp
  intro W hw m C hm hc
  let L := Real.log ((N : ℝ)+2)
  have hl : 1 ≤ L := hg
  have hl' : 0 ≤ L := by linarith
  have he := Nat.cast_le (α := ℝ) |>.mpr (extra_le (b := b) hm hc hw)
  push_cast at he
  calc
    _ ≤ L^(ℓ+1)*((multiplier b H : ℝ)*Ram.bits N*(m+1)) :=
      mul_le_mul_of_nonneg_left he (pow_nonneg hl' _)
    _ ≤ L^(ℓ+1)*((multiplier b H : ℝ)*(3*L)*(m+1)) := by
      gcongr
      exact bits_log _ hl
    _ = (m+1 : ℝ)*(3*multiplier b H * L^(ℓ+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

def Uniform : Prop :=
  ∃ Q Q' : Program, Q.IsDeterministic ∧ Q'.IsDeterministic ∧ ∃ c c' : ℕ,
    ∀ b e : ℕ, ∃ D D' : ℕ, ∀ ℓ H : ℕ, PriceLink.factor D D' b e ≤ H →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ W : ℕ,
      PriceLink.factor D D' b e * Ram.bits N ≤ W → W ≤ H * Ram.bits N →
      Ready Q Q' c D c' D' N b e ℓ W δ

theorem uniform (h : PriceLink.Uniform) : Uniform := by
  obtain ⟨Q,Q',hQ,hQ',c,c',hs⟩ := h
  refine ⟨Q,Q',hQ,hQ',c,c',fun b e => ?_⟩
  obtain ⟨D,D',hD⟩ := hs b e
  refine ⟨D,D',fun ℓ H hH δ hδ => ?_⟩
  filter_upwards [hD (ℓ+1) H hH δ hδ,slack_eventually b H ℓ hδ] with N h₁ h₂
  exact fun W hlo hhi => ⟨h₁ W hlo hhi,h₂ W hhi⟩

theorem uniform_of_flow (h : MinCostFlowStatement) : Uniform :=
  uniform (PriceLink.uniform_of_flow h)

variable (h : Ready Q Q' c D c' D' N b e ℓ W δ)
include h

theorem Ready.cost {t : ℕ} (hm : m ≤ N) (hc : C ≤ m)
    (ht : Real.log ((N : ℝ)+2)^(ℓ+1) * (PriceLink.allowance C N b A t : ℝ) ≤
      (C+1 : ℝ)*((N : ℝ)+2)^δ) :
    Real.log ((N : ℝ)+2)^ℓ * ((PriceLink.allowance C N b A t + extra m C b W : ℕ) : ℝ) ≤
      (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  have hl := h.trial.large
  have hc' : (C+1 : ℝ)*((N : ℝ)+2)^δ ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by gcongr
  have hsum := add_le_add (ht.trans hc') (h.slack m C hm hc)
  rw [← mul_add,pow_succ,← two_mul] at hsum
  let L := Real.log ((N : ℝ)+2)
  have h₀ : 0 ≤ L := by unfold L; linarith
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [Nat.cast_add]
  calc
    _ ≤ L * (L^ℓ*((PriceLink.allowance C N b A t : ℝ) + extra m C b W)) :=
      mul_le_mul_of_nonneg_right (by unfold L; linarith) (by positivity)
    _ = L^ℓ * L * ((PriceLink.allowance C N b A t : ℝ) + extra m C b W) := by ring
    _ ≤ _ := hsum

theorem Ready.place (hm : m ≤ N) (hc : C ≤ m) (hA : A ≤ N^e)
    (hj : j+1 ≤ (N+2)^4) (hx : x.base ≤ frontier N (exponent D D' e) j) :
    (x.call m C N b A).start < 2^W ∧
    (x.call m C N b A).start ≤ frontier N (exponent D D' e) (j+1) ∧
    (x.trial m C N b A).Valid C W ∧
    (x.trial m C N b A).base+C+ordinaryCount N b A < 2^W ∧
    36 < 2^W ∧ 2*A < 2^W := by
  let d := exponent D D' e
  have hd : 19 ≤ d := by unfold d PriceLink.exponent; omega
  have he : e ≤ d := by unfold d PriceLink.exponent; omega
  have hn := h.trial.allow.1
  have hro := (le_max_left _ _).trans (h.trial.horizon A hA)
  have ht : ordinaryCount N b A ≤ (N+2)^4 * 2 := by
    rw [ordinaryCount,Nat.sub_add_cancel (trialRounds_pos (by omega) _ _)]
    exact Nat.mul_le_mul_right _ hro
  have hsmall : 41*m+8*C+ordinaryCount N b A+17 ≤ 2^(d*Ram.bits N) := by
    calc
      _ ≤ 128*(N+2)^4 := by
        have hN : N+2 ≤ (N+2)^4 := Nat.le_self_pow (by decide) _
        omega
      _ ≤ (N+2)^7*(N+2)^4 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 7)
      _ = (N+2)^(7+4) := (pow_add _ _ _).symm
      _ ≤ (N+2)^d := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := below N d
  have hs : (x.call m C N b A).start ≤ frontier N d (j+1) := by
    rw [Addr.next,frontier,Nat.succ_mul j]
    change x.base ≤ frontier N d j at hx
    unfold frontier at hx
    omega
  have hlim := ForestRound.count_le (u := 1) hn hj (Nat.one_le_pow _ _ (by omega))
  have hs' : (x.call m C N b A).start < 2^W :=
    lt_of_lt_of_le (by omega) (room_encoded h.trial.word (by omega) hs (Nat.zero_le _) (Nat.two_pow_pos 0))
  have hseed : x.seed m + pairSpace C (ordinaryCount N b A) < 2^W := by
    dsimp only [Addr.call] at hs'
    omega
  obtain ⟨hvalid,hslots⟩ := pair_valid (v := Normalize.trialPtr m x.sg x.sz (x.work m)) (m := C) (ordinaryCount N b A) hseed
  have ha := (PriceLink.arithmetic (hA.trans (Nat.pow_le_pow_right (by omega) he)) h.trial.low).2.2
  have hw : 6 ≤ W := by
    have hle := h.trial.low
    have hpos : 1 ≤ Ram.bits N := Nat.succ_pos _
    exact le_trans (by unfold scale; omega : 6 ≤ scale (exponent D D' e)+1)
      ((Nat.le_mul_of_pos_right _ hpos).trans hle)
  exact ⟨hs',hs,hvalid,hslots,lt_of_lt_of_le (by decide : 36 < 2^6)
    (Nat.pow_le_pow_right (by decide) hw),by omega⟩

theorem Ready.limit {u : ℕ} (hj : j+1 ≤ (N+2)^4) (hu : u ≤ (N+2)^4) :
    frontier N (exponent D D' e) (j+1+3*u+6) < 2^W := by
  have hlim := ForestRound.count_le h.trial.allow.1 hj hu
  have hfr := le_refl (frontier N (exponent D D' e) (j+1+3*u+6))
  have hfit := room_encoded h.trial.word (by omega) hfr (Nat.zero_le _) (Nat.two_pow_pos 0)
  omega

end GraphicMI.Ram.Raw
