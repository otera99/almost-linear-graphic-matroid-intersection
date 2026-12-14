module

public import GraphicMI.Ram.PriceOrderPayload

/-!
# Price extraction on the exact centroid trajectory

The first solver has already returned the last dispatch on the perturbed
weights. The second solver is used through the price driver on the
unperturbed residual network in the same vertex and arc order.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceOrder
open WordRAM LGraph CentroidRoots FlowDriver

set_option synthInstance.maxSize 8192

variable {n r m N b A c D j d : ℕ} {Q P : Program} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)}

noncomputable def restored (Z : PairTables G H T U N) (a : Fin m → ℤ) :=
  Coupling.network (Z.L.shape.gates.network 1 N) (Z.R.shape.gates.network 1 N) (N+1) a

noncomputable def finalData (Z : PairTables G H T U N) (P : Program) (cw B : ℕ)
    (a w : Fin m → ℤ) (F : Finset (Fin m)) :=
  let g := (Z.order.dispatch (Z.net 1 1 w) P cw N).flow
  prepared (Z.L.shape.gates.network 1 N) (Z.R.shape.gates.network 1 N)
    Z.order a g N B F

def Output (Q : Program) (c D N : ℕ) (xs : List ℕ) (B : ℕ)
    (cert : Certified (Fin m)) (t : ℕ) :=
  let w := wordSize (scale D+4) xs
  w ≤ widthBound D * Ram.bits N ∧ ∀ ω, ∃ s, RunsTo w (PriceDriver.prog Q c) xs ω
    (SplitCheck.payload (Equiv.refl _) B cert) s ∧ s ≤ 801*t+80*m+300

variable (h : Allowance Q c D N b d j δ) (hA : A ≤ N^d)
    (a : Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)

include h hA ha in
theorem stage (hm : Fintype.card (Fin m) ≤ N) (Z : PairTables G H T U N)
    (P : Program) (cw : ℕ) (ξ : Fin m → Fin (perturbRange N b)) (F : Finset (Fin m)) :
    let w := perturb a N ξ
    let z := Z.joint P cw w
    let u := Coupling.rawPrice (z.L.shape.gates.network 1 N)
      (z.R.shape.gates.network 1 N) a z.flow hm hm ξ z.optimum
    let cert : Certified (Fin m) := ⟨F,PriceSplit.first a u,PriceSplit.second a u⟩
    ∃ t, Output Q c (max D d) N (finalData Z P cw A a w F) A cert t ∧
      Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro w z u cert
  have hone : 1 ≤ N := by have := h.1; omega
  have hf := pair_conforms Z.L Z.R Z.order h.1 hm hone hone hA a ha ξ
  have hc (i) : ((restored Z a).cost i).natAbs ≤ N^d := by
    rcases i with i|i|i|i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change (-a i).natAbs ≤ _
      rw [Int.natAbs_neg]
      exact (ha i).trans hA
    · exact Nat.zero_le _
  have hopt := Coupling.restore_min (z.L.shape.gates.network 1 N)
    (z.R.shape.gates.network 1 N) a z.flow hm hm ξ z.optimum
  obtain ⟨t,ht,htime⟩ := h.2.2 Z.order (restored Z a) (Z.net 1 1 w)
    z.flow _ hopt hf hc
  refine ⟨t,?_,by simpa only [Fintype.card_fin] using htime⟩
  exact generate (z.L.shape.gates.network 1 N) (z.R.shape.gates.network 1 N)
    Z.order a z.flow hm ξ z.optimum hA ha h.2.1 ht F

variable (X : Source G N) (Y : Source H N)

noncomputable def ordinary (P : Program) (cw b A : ℕ) :=
  Policy.certified (PairTables.policy P cw (X.ordinary Y)) X.size
    (selected_spanning G) (selected_spanning H) a b A

include ha in
theorem guarantee (P : Program) (cw : ℕ) (hN : 2 ≤ N) (hb : 0 < b) :
    Restart.Guarantee (ordinary a X Y P cw b A) (Certified.Valid G H a) (N^b) :=
  Policy.certified_guarantee _ _ _ _ a hN hb (fun i => by have := ha i; omega)

include h hA ha in
theorem ordinary_trial (P : Program) (cw : ℕ) (τ : AlgorithmTape (Fin m) N b A)
    (cert : Certified (Fin m)) (hout : ordinary a X Y P cw b A τ = some cert) :
    let w := perturb a N τ.1
    let step := Policy.step (PairTables.policy P cw (X.ordinary Y)) w
    let start := (selected G m,selected H m)
    let i := trialRounds N b A - 1
    let U := trialLeft step start i τ.2
    let V := trialRight step start i τ.2
    ∃ (hu : G.SpanningForest U) (hv : H.SpanningForest V),
      let Z := (X.stage hu).pair (Y.stage hv)
      cert.forest = Coupling.selected (Z.order.dispatch (Z.net 1 1 w) P cw N).flow ∧
      ∃ t, Output Q c (max D d) N (finalData Z P cw A a w cert.forest) A cert t ∧
        Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro w step start i U V
  let policy := PairTables.policy P cw (X.ordinary Y)
  have hs := (Policy.spec policy X.size w).invariant (init := start)
    ⟨selected_spanning G,selected_spanning H⟩ i τ.2
  obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp hout
  refine ⟨hs.1,hs.2,?_⟩
  intro Z
  exact ⟨(Policy.selected policy X.size (selected_spanning G) (selected_spanning H)
    a τ hF).symm,stage h hA a ha X.size Z P cw τ.1 F⟩

end GraphicMI.Ram.PriceOrder
