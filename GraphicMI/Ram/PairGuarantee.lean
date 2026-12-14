module

public import GraphicMI.Ram.PairStep
import Mathlib.Tactic.Linarith

/-! A single linked program with retries. Every completed execution
returns a correct certificate, and each retry starts on fresh bits. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM Fresh Normalize FlowDriver Sampling Filter
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000

variable {m n r N b d A k l D c γ H₀ : ℕ} {Q : Program} {δ : ℝ}

def Delivered (p : Program) (γ H₀ N b A k l : ℕ)
    (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ) (T : ℝ≥0∞) :=
  let xs := inputWords G H a N (b+2) A k l
  let W := wordSize γ xs
  W ≤ H₀ * Ram.bits N ∧
    Repeat.Guarantee W p xs (output (k := k) (l := l) G H)
      (LGraph.DoublePacking.Optimal (a ∘ Restrict.index (live G H)))
      T T ((N^b:ℕ):ℝ≥0∞)⁻¹

theorem verified (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)
    (hQ : Q.IsDeterministic) (hc : 1 ≤ γ)
    (h : PackingBudget.Ready Q c D N (b+2) d 0
      (wordSize γ (inputWords G H a N (b+2) A k l)) (δ/2))
    (hw : wordSize γ (inputWords G H a N (b+2) A k l) ≤ H₀ * Ram.bits N)
    (hm : 2*m ≤ N) (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ m) (hl' : l ≤ m)
    (hA : A ≤ N^d) (hone : 1 ≤ A) (ha : ∀ i, (a i).natAbs ≤ A)
    (hslots : 1+block (ForestRound.exponent D+2)*1 ≤ (N+2)^1)
    (hL : 1000 ≤ ((N:ℝ)+2)^(δ/2))
    (hall : ∀ j ≤ envelope N (scaledRounds N (b+2) A), Allowance N b j δ) :
    Delivered (program Q c (ForestRound.exponent D+2)) γ H₀ N b A k l G H a (Repeat.limit N δ) := by
  let R := ForestRound.exponent D+2
  let w := wordSize γ (inputWords G H a N (b+2) A k l)
  let s : Settings N (b+2) d w := ⟨h.localRun.allow.1,h.localRun.setup⟩
  have hN := s.big
  have hm' : m ≤ N := by omega
  have hd : 4 ≤ R := by unfold R ForestRound.exponent; omega
  have hroom := Repeat.room (xs := inputWords G H a N (b+2) A k l)
    size_mem (length_le hm') hc hd (le_refl 1) hslots
  have hs : 6+6*m < 2^w := by simpa [w] using hroom.width
  obtain ⟨X⟩ := Raw.source G (live G H) (left_loopless G H) hm'
  obtain ⟨Y⟩ := Raw.source H (live G H) (right_loopless G H) hm'
  have hi := live_le G H
  have hn : Fintype.card (Fin (live G H).card ⊕ Fin (live G H).card) ≤ N := by
    simp [Fintype.card_sum]; omega
  have uk := hk'.trans hm'
  have ul := hl'.trans hm'
  have hk₀ : k+l ≤ N := by omega
  have hk₁ : k+l ≤ 2*(m+1) := by omega
  let a' := a ∘ Restrict.index (live G H)
  have ha' : ∀ i, a' i ≤ (A:ℤ) := by
    intro i
    have := ha (Restrict.index (live G H) i)
    unfold a'
    rw [Function.comp_apply]
    omega
  have hest := pair_estimate X Y hn (prog Q c) (scale D+4) () () hk hl uk ul a'
    (fixed _ N (b+2) A) (fixed _ N (b+2) A) s hk₀ hone ha' (Nat.succ_pos _)
  have hn' := count_le (N := N) (b := b+2) (A := A) hi hk₁
  obtain ⟨t,ht,hcost⟩ := h.cost m A _ hA hn'
  rw [pow_zero,one_mul] at hcost
  refine ⟨hw,Repeat.fast (t := 0) (T := t)
    (step G H a X Y hn hk hl uk ul h hQ hm' hk₀ hk₁ hA hone ha hs ht) hroom (links Q c R).1 rfl
    hest hN hL hm' ?_ hcost (hall _ ?_)⟩
  · rw [Repeat.overhead,input_length]
    have hh : len.size ≤ 10 := by decide
    omega
  · have he : rounds N (b+2) A = scaledRounds N (b+2) A :=
      Nat.sub_add_cancel (ForestRound.scaled_positive hN _ _)
    refine hn'.trans ?_
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm' _))

def AtSize (p : Program) (γ H₀ b d N : ℕ) (δ : ℝ) : Prop :=
  ∀ {m n r k l A : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ), 2*m ≤ N → Raw.Names G N d → Raw.Names H N d →
    0 < k → 0 < l → k ≤ m → l ≤ m → A ≤ N^d → 1 ≤ A → (∀ i, (a i).natAbs ≤ A) →
      Delivered p γ H₀ N b A k l G H a (Repeat.limit N δ)

theorem eventually (h : PackingBudget.Uniform) (b d : ℕ) :
    ∃ (p : Program) (γ H₀ : ℕ), 1 ≤ γ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, AtSize p γ H₀ b d N δ := by
  obtain ⟨Q,hQ,c,_,hs⟩ := h
  obtain ⟨D,hd⟩ := hs (b+2) d
  let R := ForestRound.exponent D+2
  let γ := ForestRound.factor D (b+2) d
  let H₀ := Repeat.upper γ d
  have hc : 1 ≤ γ := by unfold γ ForestRound.factor; omega
  refine ⟨program Q c R,γ,H₀,hc,fun δ hδ => ?_⟩
  filter_upwards [hd 0 H₀ (Repeat.le_upper γ d) (δ/2) (by linarith),
    eventually_ge_atTop (b+2),eventually_ge_atTop (block R),
    polylog_le_rpow 1000 0 (δ := δ/2) (by linarith),scaled_overhead b (b+2) d hδ]
    with N hready hb hslots hL hall
  intro m n r k l A G H a hm hG hH hk hl hk' hl' hA hone ha
  rw [pow_zero,mul_one] at hL
  have hm' : m ≤ N := by omega
  have hk₀ : k+l ≤ N := by omega
  obtain ⟨hlo,hhi⟩ := Repeat.interval size_mem (length_le hm')
    (values_le hG hH hm' hk₀ hb hA ha) γ
  exact verified G H a hQ hc (hready _ hlo hhi) hhi hm hk hl hk' hl' hA hone ha
    (by rw [pow_one,mul_one]; unfold R at hslots; omega) hL (hall A hA)

end GraphicMI.Ram.PairEntry
