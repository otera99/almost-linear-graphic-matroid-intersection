module

public import GraphicMI.Ram.LoopCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform bounds on the loop counter and live address space.
The word constant may be increased to cover the caller's own arrays. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots FlowDriver Reduction Filter

variable {m n r N j u R d D W w A b e : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)}

theorem Limits.prefix (h : Limits N m n r D d j W w R) (hu : u ≤ R) :
    Limits N m n r D d j W w u :=
  { h with count := by have := h.count; omega }

theorem source_limits (X : Source G N) (Y : Source H N)
    (hd : 19 ≤ d) (hD : D ≤ d) (hw : (W+d+1)*Ram.bits N ≤ w)
    (hj : j+3*u+1 ≤ (N+2)^W)
    (hlo : (scale D+1)*Ram.bits N ≤ w) (hhi : w ≤ Ram.bits N / 4000 * Ram.bits N) :
    Limits N m n r D d j W w u := by
  have hm : m ≤ N := by simpa using X.size
  exact ⟨X.compact,Y.compact,hm,hD,hd,hw,hj,enough_bits (Project.room hm hlo).1.wide hhi⟩

theorem count_le (hN : 2 ≤ N) (hj : j ≤ (N+2)^4) (hu : u ≤ (N+2)^4) :
    j+3*u+8 ≤ (N+2)^6 := by
  have hx := Nat.pow_le_pow_left (by omega : 4 ≤ N+2) 2
  have hz : 1 ≤ (N+2)^4 := Nat.one_le_pow _ _ (by omega)
  rw [show (6:ℕ) = 4+2 from rfl,pow_add]
  nlinarith [Nat.mul_le_mul_left ((N+2)^4) hx]

theorem rounds_small (b e : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ N^e, max (trialRounds N b A) (scaledRounds N b A) ≤ (N+2)^4 := by
  filter_upwards [trialRounds_eventually b e,scaledRounds_eventually b e] with N ht hs
  intro A ha
  have hp : 0 ≤ Real.log ((N : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hl := Real.log_le_self (by positivity : 0 ≤ (N : ℝ)+2)
  refine max_le ?_ ?_
  · have h := (ht A ha).trans ((pow_le_pow_left₀ hp hl 3).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ (N : ℝ)+2)
        (by decide : 3 ≤ 4)))
    exact_mod_cast h
  · exact_mod_cast (hs A ha).trans (pow_le_pow_left₀ hp hl 4)

end GraphicMI.Ram.ForestRound
