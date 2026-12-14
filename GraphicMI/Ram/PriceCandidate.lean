module

public import GraphicMI.Ram.PriceLinkLast
import Mathlib.Tactic.Positivity

/-! The candidate and its prices are defined on all tapes. The RAM
evaluates both checks after constructing that candidate. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM LGraph CentroidRoots FlowDriver

set_option synthInstance.maxSize 8192

variable {n r m N c D c' D' b A d j : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {Q Q' : Program} (a : Fin m → ℤ) (X : Source G N) (Y : Source H N)
    (τ : AlgorithmTape (Fin m) N b A)

noncomputable def candidate (P : Program) (cw : ℕ) : Certified (Fin m) :=
  let p := PairTables.policy P cw (X.ordinary Y)
  let z := Policy.lastRawPrice p X.size (selected_spanning G) (selected_spanning H) a τ
  ⟨algorithmCandidate a N b A (Policy.step p) (selected G m,selected H m) τ,
    PriceSplit.first a z,PriceSplit.second a z⟩

theorem candidate_guard (P : Program) (cw : ℕ) :
    let cert := candidate a X Y τ P cw
    PriceOrder.ordinary a X Y P cw b A τ =
      if SplitCheck.bit (G.Forest cert.forest ∧ H.Forest cert.forest) = 1 then some cert else none := by
  classical
  unfold PriceOrder.ordinary Policy.certified Policy.attempt algorithmAttempt
  dsimp only [candidate]
  rw [if_congr SplitCheck.bit_eq.symm rfl rfl]
  split <;> rfl

theorem candidate_selected (P : Program) (cw : ℕ) :
    let p := PairTables.policy P cw (X.ordinary Y)
    let z := Policy.lastJoint p X.size (selected_spanning G) (selected_spanning H) a τ
    (candidate a X Y τ P cw).forest = Coupling.selected z.flow := by
  intro p z
  let w := perturb a N τ.1
  let i := trialRounds N b A - 1
  let start := (selected G m,selected H m)
  have hi := (Policy.spec p X.size w).invariant (init := start)
    ⟨selected_spanning G,selected_spanning H⟩ i τ.2
  have he : Policy.step p w (trialLeft (Policy.step p w) start i τ.2)
      (trialRight (Policy.step p w) start i τ.2) = z.round := by
    rw [Policy.step,dite_eq_left hi]
    rfl
  change (Policy.step p w (trialLeft (Policy.step p w) start i τ.2)
    (trialRight (Policy.step p w) start i τ.2)).candidate = _
  rw [he]
  rfl

theorem candidate_final (h : Reduction.Allowance Q c D N b d j δ)
    (hp : PriceOrder.Allowance Q' c' D' N b d j δ)
    (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A) :
    let w := perturb a N τ.1
    let step := Policy.step (PairTables.policy (prog Q c) (scale D+4) (X.ordinary Y)) w
    let state := trialState step (selected G m,selected H m) τ.2
    let i := trialRounds N b A - 1
    let cert := candidate a X Y τ (prog Q c) (scale D+4)
    ∃ (hu : G.SpanningForest (state i).1) (hv : H.SpanningForest (state i).2) (t s : ℕ),
      Final (X.stage hu) (Y.stage hv) a w Q Q' c D c' D' A cert t s ∧
      Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
      Real.log ((N : ℝ)+2)^j * (s : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro w step state i cert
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
  refine ⟨hu,hv,ts ⟨i,hi⟩,s,⟨ha,hpair,?_,?_⟩,?_,by simpa only [Fintype.card_fin] using hsc⟩
  · exact candidate_selected a X Y τ (prog Q c) (scale D+4)
  · exact ordered (q.L.shape.gates.network 1 N) (q.R.shape.gates.network 1 N)
      Z.order a q.flow X.size τ.1 q.optimum ha hlim hs cert.forest
  · have hl : 0 ≤ Real.log ((N : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => (ts i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨i,hi⟩))
      (pow_nonneg hl j)).trans ht

end GraphicMI.Ram.PriceLink
