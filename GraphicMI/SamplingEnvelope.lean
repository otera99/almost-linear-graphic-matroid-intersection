module

public import GraphicMI.SamplingOverhead
public import GraphicMI.SamplingTable
import Mathlib.Tactic.Linarith

/-! The four sampling budgets share a single asymptotic envelope. -/

@[expose] public section
namespace GraphicMI.Sampling

variable {m N k l b A R : ℕ}

theorem fixed_envelope (hm : m ≤ N) :
    m + 1 + (Fintype.card (Fin (R-1+1) × Bool)+1) ≤ envelope N R := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold envelope
  have hr : R-1+1 ≤ R+1 := by omega
  have hl : N+2 ≤ (Nat.clog 2 N + 3)^2 * (N+2) := Nat.le_mul_of_pos_left _ (by positivity)
  refine le_trans ?_ (Nat.mul_le_mul_left (R+3) hl)
  nlinarith

theorem packing_envelope (hm : m ≤ N) (hk : k ≤ N) :
    factor N b A * (Nat.clog 2 k * m + (k-1)) ≤ envelope N (scaledRounds N b A) := by
  apply Nat.mul_le_mul
  · unfold factor rounds; omega
  · refine (Nat.add_le_add (Nat.mul_le_mul (Nat.clog_mono_right 2 hk) hm)
      ((Nat.sub_le k 1).trans hk)).trans ?_
    nlinarith [Nat.zero_le (Nat.clog 2 N ^ 2 * N)]

theorem arbor_envelope (hm : m ≤ N) :
    factor N b A * ((Nat.clog 2 m + 2) * (Nat.clog 2 N * m + N)) ≤
      envelope N (scaledRounds N b A) := by
  apply Nat.mul_le_mul
  · unfold factor rounds; omega
  · rw [pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul (by have := Nat.clog_mono_right 2 hm; omega)
      (by nlinarith [Nat.mul_le_mul_left (Nat.clog 2 N) hm])

theorem pair_envelope (hm : m ≤ N) (hk : k+l ≤ N) :
    m+1+(rounds N b A+1)+factor N b A * (2 * Nat.clog 2 N * m + (k-1+(l-1))) ≤
      envelope N (scaledRounds N b A) := by
  let R := scaledRounds N b A
  have hr : rounds N b A ≤ R+1 := by unfold rounds R; omega
  have h₀ : m+1+(rounds N b A+1) ≤ (R+3)*(N+2) := by nlinarith
  have h₁ : factor N b A ≤ R+3 := by unfold factor; omega
  have h₂ : 2 * Nat.clog 2 N * m + (k-1+(l-1)) ≤ 2 * Nat.clog 2 N * N + N :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hm) (by omega)
  refine (Nat.add_le_add h₀ (Nat.mul_le_mul h₁ h₂)).trans ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.zero_le (Nat.clog 2 N ^ 2 * N)]

end GraphicMI.Sampling
