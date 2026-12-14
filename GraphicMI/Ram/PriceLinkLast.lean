module

public import GraphicMI.Ram.PriceLinkBlock
import Mathlib.Tactic.Positivity

/-! The exact two solver receipts for the final ordinary round. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep LGraph CentroidRoots FlowDriver

set_option synthInstance.maxSize 8192

variable {n r m N c D B t c' D' s b A d j : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    {Q Q' : Program} (a w : Fin m → ℤ)

noncomputable def finalInstance (Q : Program) (c D : ℕ) :=
  let Z := L.pair R
  let g := (Reduction.answer Z.order (Z.net 1 1 w) Q c D N).flow
  PriceOrder.instanceOf Z.order.price ((PriceOrder.restored Z a).residual g)

def Final (Q Q' : Program) (c D c' D' B : ℕ) (cert : Certified (Fin m)) (t s : ℕ) :=
  let Z := L.pair R
  let g := (Reduction.answer Z.order (Z.net 1 1 w) Q c D N).flow
  let ys := PriceOrder.finalData Z (prog Q c) (scale D+4) B a w cert.forest
  (∀ i, (a i).natAbs ≤ B) ∧ Reduction.PairRun Q c D 1 1 L R w t ∧
    cert.forest = Coupling.selected g ∧
    Delivers Q' c' D' N B m (finalInstance L R a w Q c D) ys
      (SplitCheck.payload (Equiv.refl _) B cert) s

variable (X : Source G N) (Y : Source H N)

theorem ordinary (h : Reduction.Allowance Q c D N b d j δ)
    (hp : PriceOrder.Allowance Q' c' D' N b d j δ)
    (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A)
    (τ : AlgorithmTape (Fin m) N b A) (cert : Certified (Fin m))
    (hout : PriceOrder.ordinary a X Y (prog Q c) (scale D+4) b A τ = some cert) :
    let w := perturb a N τ.1
    let step := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) w
    let start := (selected G m,selected H m)
    let i := trialRounds N b A - 1
    let U := trialLeft step start i τ.2
    let V := trialRight step start i τ.2
    ∃ (hu : G.SpanningForest U) (hv : H.SpanningForest V) (t s : ℕ),
      Final (X.stage hu) (Y.stage hv) a w Q Q' c D c' D' A cert t s ∧
      Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
      Real.log ((N : ℝ)+2)^j * (s : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro w step start i U V
  have hi : i < trialRounds N b A := by
    have := trialRounds_pos (show 0 < N by have := h.1; omega) b A
    unfold i
    omega
  obtain ⟨ts,htr,ht⟩ := Reduction.ordinary_trial X Y h hA a ha τ
  obtain ⟨hu,hv,hpair⟩ := htr ⟨i,hi⟩
  let Z := (X.stage hu).pair (Y.stage hv)
  let q := Z.joint (prog Q c) (scale D+4) w
  let P := PriceOrder.restored Z a
  have hone : 1 ≤ N := by have := h.1; omega
  have hf := pair_conforms Z.L Z.R Z.order h.1 X.size hone hone hA a ha τ.1
  have hc (e) : (P.cost e).natAbs ≤ N^d := by
    rcases e with e|e|e|e
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change (-a e).natAbs ≤ _
      rw [Int.natAbs_neg]
      exact (ha e).trans hA
    · exact Nat.zero_le _
  have hopt := Coupling.restore_min (q.L.shape.gates.network 1 N)
    (q.R.shape.gates.network 1 N) a q.flow X.size X.size τ.1 q.optimum
  obtain ⟨s,hs,hsc⟩ := hp.2.2 Z.order P (Z.net 1 1 w) q.flow _ hopt hf hc
  have hlim : widthBound D' * Ram.bits N ≤ Ram.bits N / 4000 * Ram.bits N := by
    have hh : scale D' ≤ scale (max D' d) := by unfold scale; omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right hh _) hh)).trans hp.2.1
  obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp hout
  refine ⟨hu,hv,ts ⟨i,hi⟩,s,⟨ha,hpair,?_,?_⟩,?_,by simpa only [Fintype.card_fin] using hsc⟩
  · exact (Policy.selected (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y))
      X.size (selected_spanning G) (selected_spanning H) a τ hF).symm
  · exact ordered (q.L.shape.gates.network 1 N) (q.R.shape.gates.network 1 N)
      Z.order a q.flow X.size τ.1 q.optimum ha hlim hs F
  · have hl : 0 ≤ Real.log ((N : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => (ts i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨i,hi⟩))
      (pow_nonneg hl j)).trans ht

variable {cert : Certified (Fin m)}

theorem Final.finish (h : Final L R a w Q Q' c D c' D' B cert t s)
    {p : Program} {f W : ℕ} (hp : p.HasAt f (block Q' c' f))
    (hw : (scale D'+1)*Ram.bits N ≤ W) (hlim : W ≤ Ram.bits N / 4000 * Ram.bits N)
    (h15 : 15 < 2^W) (hN : N+1 < 2^W) (hU : 4*(N*B) < 2^W) (hB : 3*B < 2^W)
    (z : ℕ × ℕ) :
    let Z := L.pair R
    let xs := Reduction.values Z.order (Z.net 1 1 w) Q c D N
    let ys := SplitCheck.payload (Equiv.refl _) B cert
    Meets W p f
      ((finishSpec L R a z B (finalInstance L R a w Q c D) c' W xs ys).withCost
        fun _ _ => finishCost m t s) := by
  have hlink : p.HasAt (f+1) (PriceBuild.code (f+1) ++ code Q' c' (f+27)) := tail_at hp
  have hb := PriceBuild.assembles L R a w h.1 h.2.1
  dsimp only at hb
  rw [← h.2.2.1] at hb
  intro Z xs ys
  refine finish_meets L R a z B hp hw hlim h15 hN hU hB
    (fun l r => hb l r z (head_at hlink) (by omega) (by omega)) h.2.2.2 ?_
  rw [← PriceBuild.packed_eq L R a w (prog Q c) (scale D+4) B cert.forest]
  have hk := PriceBuild.packed_length (PriceBuild.base L R a)
    (PriceBuild.vec L R w (prog Q c) (scale D+4)) (PriceBuild.aug L R a w (prog Q c) (scale D+4))
    N B a cert.forest
  exact hk.trans (congrArg₂ (PriceBuild.packSize m) (PriceBuild.nodes_eq L R) (PriceBuild.count_eq L R))

end GraphicMI.Ram.PriceLink
