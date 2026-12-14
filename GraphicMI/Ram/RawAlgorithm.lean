module

public import GraphicMI.Ram.RawEntry
public import GraphicMI.Ram.RawRun
import Mathlib.Tactic.Linarith

/-!
# One program for all sizes and exponents in the almost-linear bound

With fixed confidence and polynomial input bounds, the program, word
constant and minimum padding length are fixed before the positive slack
δ in the exponent is chosen. Padding changes only one field of the header
and the trial parameters. No dummy graph edges or vertices are added.
-/

@[expose] public section
namespace GraphicMI.Ram.Raw

open WordRAM Filter Sampling
open scoped ENNReal

variable {b e N M m n r A γ H₀ : ℕ} {p : Program} {δ : ℝ}

def Delivered (p : Program) (γ H₀ N b A : ℕ)
    (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (T : ℝ≥0∞) : Prop :=
  let xs := inputWords G H a N (b+1) A
  let W := wordSize γ xs
  W ≤ H₀ * Ram.bits N ∧
    Repeat.Guarantee W p xs (fun x => PriceLink.buffer A (some x)) (Valid G H a A)
      T T ((N^b:ℕ):ℝ≥0∞)⁻¹

def AtSize (p : Program) (γ H₀ b e N : ℕ) (δ : ℝ) : Prop :=
  ∀ {m n r A : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ), m ≤ N → Names G N e → Names H N e →
      A ≤ N^e → (∀ i, (a i).natAbs ≤ A) →
        Delivered p γ H₀ N b A G H a (Repeat.limit N δ)

theorem eventually (h : Uniform) (b e : ℕ) :
    ∃ (p : Program) (γ H₀ : ℕ), 1 ≤ γ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, AtSize p γ H₀ b e N δ := by
  obtain ⟨Q,Q',hQ,hQ',c,c',hs⟩ := h
  obtain ⟨D,D',hd⟩ := hs (b+1) e
  let d := PriceLink.exponent D D' e
  let γ := PriceLink.factor D D' (b+1) e
  let p := Entry.prog Q Q' c c' d
  let H₀ := Repeat.upper γ e
  have hc : 1 ≤ γ := by unfold γ PriceLink.factor; omega
  have he : 4 ≤ d := by unfold d PriceLink.exponent; omega
  refine ⟨p,γ,H₀,hc,fun δ hδ => ?_⟩
  filter_upwards [hd 0 H₀ (Repeat.le_upper γ e) (δ/2) (by linarith),
    eventually_ge_atTop (b+1),Repeat.slots_eventually (b+1) e d,
    polylog_le_rpow 1000 0 (δ := δ/2) (by linarith),ordinary_overhead b (b+1) e hδ]
    with N hready hb hslots hl hall
  intro m n r A G H a hm hG hH hA ha
  rw [pow_zero,mul_one] at hl
  obtain ⟨hlo,hhi⟩ := Repeat.interval size_mem (length_le hm) (values_le hG hH hm hb hA ha) γ
  have hu := hready _ hlo hhi
  obtain ⟨R,bill,t,hest,ht,hr⟩ := hu.run_bounded G H a (Entry.linked Q Q' c c' d)
    hQ hQ' (Nat.succ_pos _) hm hA ha
  rw [pow_zero,one_mul] at ht
  exact ⟨hhi,Entry.verified hc he hm hu.trial.allow.1 (hslots A hA) hl (hall A hA) hest ht hr⟩

theorem bits_max (m M : ℕ) :
    Ram.bits (max m M) ≤ Ram.bits M * Ram.bits m := by
  rcases le_total m M with h | h
  · rw [max_eq_right h]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · rw [max_eq_left h]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- The number of edges is always the real, unpadded length of each
column. The same padding base works simultaneously for every δ > 0. -/
noncomputable def budget (C m : ℕ) (δ : ℝ) :=
  ENNReal.ofReal ((C:ℝ)*((m:ℝ)+2)^(1+δ))

theorem limit_le (hM : M ≤ N) (hδ : 0 < δ) :
    let B := max m M
    let slack := if N ≤ m then δ else (1 : ℝ)
    Repeat.limit B slack ≤ budget ((N+2)^2) m δ := by
  dsimp only [Repeat.limit,budget]
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1:ℝ) ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  split
  next h =>
    rw [max_eq_left (hM.trans h)]
    exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ (N+2)^2 from Nat.one_le_pow _ _ (by omega)))
  next h =>
    have hu : max m M + 2 ≤ N+2 := by omega
    have hv : ((max m M:ℕ):ℝ)+2 ≤ (N:ℝ)+2 := by exact_mod_cast hu
    have hs : 1 ≤ ((m:ℝ)+2)^(1+δ) := Real.one_le_rpow h1 (by linarith)
    refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) ((N+2)^2)) hs)
    rw [show (1:ℝ)+1 = (2:ℕ) by norm_num,Real.rpow_natCast]
    push_cast at hv ⊢
    exact pow_le_pow_left₀ (by positivity) hv 2

theorem padded (h : Uniform) (b e : ℕ) :
    ∃ (p : Program) (γ H₀ M : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧ ∀ δ : ℝ, 0 < δ →
      ∃ C : ℕ, 1 ≤ C ∧ ∀ {m n r A : ℕ} (G : LGraph (Fin n) (Fin m))
        (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ),
          Names G m e → Names H m e → A ≤ (max m 2)^e → (∀ i, (a i).natAbs ≤ A) →
          Delivered p γ H₀ (max m M) b A G H a (budget C m δ) := by
  obtain ⟨p,γ,H₀,hγ,hs⟩ := eventually h b e
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hs 1 one_pos)
  let M' := max M 2
  refine ⟨p,γ,H₀,M',hγ,le_max_right _ _,fun δ hδ => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs δ hδ)
  let N' := max N M'
  refine ⟨(N'+2)^2,Nat.one_le_pow _ _ (by omega),?_⟩
  intro m n r A G H a hG hH hA ha
  have hrun : AtSize p γ H₀ b e (max m M') (if N' ≤ m then δ else 1) := by
    split
    next h => exact hN _ ((le_max_left N M').trans (h.trans (le_max_left _ _)))
    next => exact hM _ ((le_max_left M 2).trans (le_max_right _ _))
  have hm : m ≤ max m M' := le_max_left _ _
  have ha' := hA.trans (Nat.pow_le_pow_left (show max m 2 ≤ max m M' by unfold M'; omega) e)
  obtain ⟨hw,hb⟩ := hrun G H a hm (hG.mono hm) (hH.mono hm) ha' ha
  have hl := limit_le (m := m) (le_max_right N M') hδ
  exact ⟨hw,hb.mono hl hl le_rfl⟩

end GraphicMI.Ram.Raw
