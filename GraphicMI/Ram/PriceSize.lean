module

public import GraphicMI.Ram.PotentialSize
public import GraphicMI.FlowPrice
import Mathlib.Data.Nat.Log

/-! Word sizes for raw and final integral prices, including negative
weights and deleted loops. The bounds for the final prices concern
the specific extractors, not arbitrary dual solutions. -/

@[expose] public section

namespace GraphicMI

namespace Ram

/-- One sign bit, at least one magnitude bit. -/
def signedWidth (z : ℤ) := Nat.log 2 z.natAbs + 2

theorem signedWidth_fits (z : ℤ) : z.natAbs < 2 ^ (signedWidth z - 1) :=
  Nat.lt_pow_succ_log_self (by decide) z.natAbs

theorem signedWidth_le {z : ℤ} {m d : ℕ} (hz : z.natAbs ≤ (m+2)^d) :
    signedWidth z ≤ d * (Nat.log 2 (m+2) + 1) + 2 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have he : (m+2)^d ≤ 2^(d * (Nat.log 2 (m+2) + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h.le _
  exact Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hz.trans he)).trans_eq
    (Nat.log_pow (by decide) _)) 2

end Ram

open Ram

theorem Coupling.rawPrice_width {V W A B E : Type*}
    [Fintype E] [Fintype V] [Fintype W] [Fintype A] [Fintype B] [DecidableEq V] [DecidableEq W]
    (L : RoutingNetwork E V A) (R : RoutingNetwork E W B) {M N r m d : ℕ}
    (a : E → ℤ) (g : Coupling.Arc E A B → ℕ) (hM : Fintype.card E ≤ M)
    (hN : Fintype.card E ≤ N) (ξ : E → Fin r)
    (h : (Coupling.network L R M (perturb a N ξ)).Minimizes g)
    (hm : Fintype.card E ≤ m) (ha : ∀ e, (a e).natAbs ≤ (m+2)^d) (e : E) :
    signedWidth (Coupling.rawPrice L R a g hM hN ξ h e) ≤
      (d + 1) * (Nat.log 2 (m+2) + 1) + 2 := by
  apply signedWidth_le
  refine (Coupling.rawPrice_bound L R a g hM hN ξ h e).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

namespace LGraph

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A m d : ℕ}

omit [Fintype V] [Fintype W] in
theorem planPrice_abs
    (P : ∀ w, (G.restrict (G.embed H)).NetworkPlan (H.restrict (G.embed H)) N w)
    (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A) (e : E) :
    (G.planPrice H P hn a τ e).natAbs + (a e - G.planPrice H P hn a τ e).natAbs =
      (a e).natAbs := by
  unfold planPrice extendPrice
  split
  · unfold PriceSplit.first liveProfit
    dsimp only
    omega
  · split <;> simp

theorem intersectionPrice_abs
    (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A) (e : E) :
    (G.intersectionPrice H hn a τ e).natAbs +
      (a e - G.intersectionPrice H hn a τ e).natAbs = (a e).natAbs :=
  G.planPrice_abs H _ hn a τ e

end LGraph

namespace FlowImplementation

universe u v e

variable (F : FlowImplementation.{u,v,e}) {V : Type u} {W : Type v} {E : Type e}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E) {N b A m d : ℕ}
  (hn : Fintype.card E ≤ N) (a : E → ℤ) (τ : AlgorithmTape E N b A)

theorem price_abs (i : E) :
    (F.price G H hn a τ i).natAbs +
      (a i - F.price G H hn a τ i).natAbs = (a i).natAbs :=
  G.planPrice_abs H (F.plans G H hn) hn a τ i

theorem price_width (ha : ∀ i, (a i).natAbs ≤ (m+2)^d) (i : E) :
    signedWidth (F.price G H hn a τ i) ≤ d * (Nat.log 2 (m+2) + 1) + 2 ∧
    signedWidth (a i - F.price G H hn a τ i) ≤ d * (Nat.log 2 (m+2) + 1) + 2 := by
  have := (F.price_abs G H hn a τ i).trans_le (ha i)
  exact ⟨signedWidth_le (by omega), signedWidth_le (by omega)⟩

end FlowImplementation
end GraphicMI
