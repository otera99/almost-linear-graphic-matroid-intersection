module

public import GraphicMI.Ram.PriceLinkSpace
import Mathlib.Tactic.Linarith

/-! Host width, program placement and the cost of linking the last
pair round with the transshipment. No gate count is a runtime input. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction
open Project (pad)

set_option synthInstance.maxSize 8192

variable {p Q Q' : Program} {n r m N c D B t c' D' s W f d j k : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} {L : Side G T N} {R : Side H U N}
    {a w : Fin m → ℤ} {cert : Certified (Fin m)}

theorem arithmetic (hB : B ≤ N^d) (hw : (scale d+1)*Ram.bits N ≤ W) :
    N+1 < 2^W ∧ 4*(N*B) < 2^W ∧ 3*B < 2^W := by
  have h := (scale_bound N d).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (show 0 < Ram.bits N from Nat.succ_pos _)).trans_le hw))
  have hp : N+2 ≤ (N+2)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N+2) (by omega : 1 ≤ d+1)
  have hb := hB.trans (Nat.pow_le_pow_left (by omega : N ≤ N+2) d)
  have hb' : B ≤ (N+2)^(d+1) :=
    hb.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hm : N*B ≤ (N+2)^(d+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) hb
  have h' : 4*((N+2)^(d+1)+2) < 2^W := lt_of_le_of_lt (by nlinarith) h
  omega

variable (h : Final L R a w Q Q' c D c' D' B cert t s)

include h

theorem Final.cost : lastCost m t s+200 ≤ 3*t+801*s := by
  obtain ⟨u,hu,rfl⟩ := h.2.1.1
  have hb := size_le_time hu.1
  have hl : m+1 ≤ (L.pair R).order.m :=
    (PriceBuild.vec_chosen L R w (prog Q c) (scale D+4)).1
  simp only [localSize,CodeOrder.instanceOf,CostNetwork.toInstance_m] at hb
  change (L.pair R).order.n+(L.pair R).order.m+2 ≤ u at hb
  unfold lastCost finishCost
  omega

theorem Final.valid (q : ℕ × ℕ) : (pairData L R (negCosts w q) 1 1 0 0).IsValid := by
  obtain ⟨u,hu,_⟩ := h.2.1.1
  let Z := L.pair R
  have he : Z.order.instanceOf (Z.net 1 1 w) = pairData L R (negCosts w q) 1 1 0 0 :=
    L.pair_exact R _ _ q 1 1 w
  rw [← he]
  exact hu.1.1.1

theorem Final.placed (hp : p.HasAt f (allocCode Q Q' c c' f))
    (hm : m ≤ N) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hD : D ≤ d) (hD' : D' ≤ d) (hB : B ≤ N^d)
    (hlo : (scale d+1)*Ram.bits N ≤ W)
    (hhi : W ≤ Ram.bits N / 4000 * Ram.bits N) (q z : ℕ × ℕ) :
    let Z := L.pair R
    let xs := values Z.order (Z.net 1 1 w) Q c D N
    let ys := SplitCheck.payload (Equiv.refl _) B cert
    Meets W p f ((allocSpec L R (negCosts w q) a z B (finalInstance L R a w Q c D)
      c c' W xs ys).withCost fun _ _ => 3*t+801*s) := by
  obtain ⟨hN,hU,hB'⟩ := arithmetic hB hlo
  have hlo₁ : (scale D+1)*Ram.bits N ≤ W := (Nat.mul_le_mul_right _ (by unfold scale; omega)).trans hlo
  have hlo₂ : (scale D'+1)*Ram.bits N ≤ W := (Nat.mul_le_mul_right _ (by unfold scale; omega)).trans hlo
  have hgo := h.linked L R a z B (tail_at hp) (Project.room hm hlo).1 hn hr hlo₁ hlo₂ hhi hN hU hB' q
  exact (alloc_meets L R _ a z B hn hr (h.valid q) hp.head hgo).withCost_mono (fun _ _ => h.cost)

theorem Final.addresses (q : ℕ × ℕ) (hD : D ≤ d) (hD' : D' ≤ d)
    (hw : (k+d+1)*Ram.bits N ≤ W) (hj : j+3 ≤ (N+2)^k)
    {base : ℕ} (hb : Project.finish base (pad m N) ≤ frontier N d j) :
    let I := pairData L R (negCosts w q) 1 1 0 0
    let J := finalInstance L R a w Q c D
    let start := Project.finish base (pad m N)
    room I c start W ∧ room J c' (next I c start) W ∧
      next J c' (next I c start) ≤ frontier N d (j+2) := by
  obtain ⟨u,hu,_⟩ := h.2.1.1
  obtain ⟨out,hout⟩ := h.2.2.2.1
  let Z := L.pair R
  have he : Z.order.instanceOf (Z.net 1 1 w) = pairData L R (negCosts w q) 1 1 0 0 :=
    L.pair_exact R _ _ q 1 1 w
  obtain ⟨ha,hb'⟩ := hu.1.place hD hw hb (by omega)
  dsimp only
  rw [← he]
  exact ⟨ha,hout.place hD' hw hb' hj⟩

end GraphicMI.Ram.PriceLink
