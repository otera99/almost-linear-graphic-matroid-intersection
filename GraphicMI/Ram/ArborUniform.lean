module

public import GraphicMI.Ram.ArborUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform deterministic and sampling budgets for all the packing
queries in one search. Each maximum is taken over finitely many budgets
and can be attained at a different query. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM Sampling LGraph
open scoped ENNReal

set_option maxHeartbeats 1200000

variable {m n f w N b R ℓ : ℕ} {p : Program} {δ : ℝ}
    (G : LGraph (Fin n) (Fin m))
    (h : ∀ k, 2 ≤ k → k ≤ m →
      PackTrial.Available G (fun _ => 1) p f w N (b+1) 1 R k ℓ δ) (hN : 2 ≤ N)

include h hN

private theorem one (k : ℕ) :
    ∃ (Q : Attempt (G.Packed k)) (bill : Cost) (t z : ℕ),
      z ≤ envelope N (scaledRounds N (b+2) 1) ∧
      Real.log ((N:ℝ)+2)^ℓ*((t+50*z:ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^δ ∧
      (k ≤ m → Estimate Q (fun Y => G.MaximumPacking k Y.labels) bill z (N^(b+1))) ∧
      (2 ≤ k → k ≤ m → PackTrial.Trial G (fun _ => 1) p f w N (b+2) 1 R k Q bill t) ∧
      (k = 0 → HEq Q (constant (empty G))) ∧ (k = 1 → HEq Q (constant (unit G))) := by
  have hc : Real.log ((N:ℝ)+2)^ℓ*((0+50*0:ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^δ := by
    simp only [zero_add,Nat.cast_zero,mul_zero]
    positivity
  match k with
  | 0 =>
    exact ⟨constant (empty G),fun _ => 0,0,0,Nat.zero_le _,hc,
      fun _ => constant_estimate (valid := fun Y : G.Packed 0 => G.MaximumPacking 0 Y.labels)
        (empty_maximum G) hN,fun hk => by omega,fun _ => HEq.rfl,fun hk => by omega⟩
  | 1 =>
    exact ⟨constant (unit G),fun _ => 0,0,0,Nat.zero_le _,hc,
      fun _ => constant_estimate (valid := fun Y : G.Packed 1 => G.MaximumPacking 1 Y.labels)
        (unit_maximum G) hN,fun hk => by omega,fun hk => by omega,fun _ => HEq.rfl⟩
  | k+2 =>
    by_cases hk : k+2 ≤ m
    · obtain ⟨Q,c,t,z,hz,he,ht,hq⟩ := h _ (by omega) hk
      exact ⟨Q,c,t,z,hz,ht,fun _ => ⟨fun ω q y hy => optimum_maximum G (he.correct ω q y hy),
        he.reject,he.positive,he.work⟩,fun _ _ => hq,fun hk => by omega,fun hk => by omega⟩
    · exact ⟨constant (⟨∅,Blocks.empty G (k+2)⟩ : G.Packed (k+2)),fun _ => 0,0,0,
        Nat.zero_le _,hc,fun h => (hk h).elim,fun _ h => (hk h).elim,
        fun h => by omega,fun h => by omega⟩

theorem aggregate :
    ∃ (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost) (T Z : ℕ),
      Z ≤ envelope N (scaledRounds N (b+2) 1) ∧
      Real.log ((N:ℝ)+2)^ℓ*((T+50*Z:ℕ):ℝ) ≤ 2*(m+1:ℝ)*((N:ℝ)+2)^δ ∧
      (∀ k ≤ m, Estimate (Q k) (fun Y => G.MaximumPacking k Y.labels) (bill k) Z (N^(b+1))) ∧
      (∀ k, 2 ≤ k → k ≤ m →
        PackTrial.Trial G (fun _ => 1) p f w N (b+2) 1 R k (Q k) (bill k) T) ∧
      Q 0 = constant (empty G) ∧ Q 1 = constant (unit G) := by
  choose Q bill t z hz hb he hq h₀ h₁ using one G h hN
  let S := Finset.range (m+1)
  have hS : S.Nonempty := ⟨0,by simp [S]⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image S t hS
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image S z hS
  refine ⟨Q,bill,t i,z j,hz j,?_,?_,?_,eq_of_heq (h₀ _ rfl),eq_of_heq (h₁ _ rfl)⟩
  · have hl : 0 ≤ Real.log ((N:ℝ)+2)^ℓ :=
      pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])) _
    have hh := add_le_add (hb i) (hb j)
    have ht : t i+50*z j ≤ t i+50*z i+(t j+50*z j) := by omega
    refine le_trans (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr ht) hl) ?_
    rw [Nat.cast_add,mul_add]
    linarith
  · intro k hk
    have hs := he k hk
    exact ⟨hs.correct,hs.reject,hs.positive,hs.work.mono (hj k (Finset.mem_range.mpr (by omega)))⟩
  · intro k hk hu j x st hf args q ω result reg hj' hx hw hv ho hr
    obtain ⟨y,u,last,run,ht,rest⟩ := hq k hk hu reg hj' hx hw hv ho hr
    have hle := hi k (Finset.mem_range.mpr (by omega))
    exact ⟨y,u,last,run,ht.trans (add_le_add_right (Nat.cast_le.mpr (by omega)) _),rest⟩

end GraphicMI.Ram.ArborTrial
