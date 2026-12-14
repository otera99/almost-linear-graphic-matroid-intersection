module

public import GraphicMI.Ram.PriceBuildMain
import Mathlib.Tactic.Positivity

/-!
# Assembly charged on the last actual centroid call

The cost of the assembler is at most another copy of the cost charged
for the final round. The weighted forest and lookup arrays originate
in that same call. The price solver is invoked on the assembled list.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep LGraph CentroidRoots FlowDriver

set_option synthInstance.maxSize 8192

variable {n r m N c D B t : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    {Q : Program} (a w : Fin m → ℤ)

def Assembles (Q : Program) (c D B t : ℕ) (F : Finset (Fin m)) :=
  let Z := L.pair R
  let xs := Reduction.values Z.order (Z.net 1 1 w) Q c D N
  let ys := PriceOrder.finalData Z (prog Q c) (scale D+4) B a w F
  ∀ (l r : SideAddr) (z : ℕ × ℕ) {p : Program} {f W : ℕ},
    p.HasAt f (code f) → 2*B < 2^W → N*B+B < 2^W →
    Meets W p f ((mainSpec (L.buffer l) (R.buffer r) z N B a W xs ys).withCost fun _ _ => t)

theorem charge (h : Reduction.PairRun Q c D 1 1 L R w t) :
    mainCost m (L.pair R).order.n (L.pair R).order.m ≤ t := by
  obtain ⟨s,hs,rfl⟩ := h.1
  have hb := Reduction.size_le_time hs.1
  have hl : m+1 ≤ (L.pair R).order.m := (vec_chosen L R w (prog Q c) (scale D+4)).1
  simp only [localSize,CodeOrder.instanceOf,CostNetwork.toInstance_m] at hb
  change (L.pair R).order.n+(L.pair R).order.m+2 ≤ s at hb
  unfold mainCost layoutCost surfaceCost cost
  omega

theorem assembles (ha : ∀ i, (a i).natAbs ≤ B)
    (h : Reduction.PairRun Q c D 1 1 L R w t) :
    let Z := L.pair R
    let g := (Reduction.answer Z.order (Z.net 1 1 w) Q c D N).flow
    Assembles L R a w Q c D B t (Coupling.selected g) := by
  let P := prog Q c
  let cw := scale D+4
  let Z := L.pair R
  let F := Coupling.selected (last L R w P cw).flow
  change Assembles L R a w Q c D B t F
  intro l r z p f W hp hB hN
  have he : ∀ i, N*B+((aug L R a w P cw).cost i).natAbs < 2^W := fun i =>
    lt_of_le_of_lt (Nat.add_le_add_left (aug_bound L R a w P cw ha i) _) hN
  have hb : ∀ i, B+(a i).natAbs < 2^W := fun i => by have := ha i; omega
  have hgo := assemble_meets (L.buffer l) (R.buffer r) z N B a hp
    (base L R a) (vec L R w P cw) (aug L R a w P cw) F
    (original_eq L R a l r z) (nodes_eq L R) (aug_eq L R a w P cw) he hb
    (vec_chosen L R w P cw)
  rw [vec_eq,packed_eq] at hgo
  exact hgo.withCost_mono (fun _ _ => charge L R w h)

variable {A b d j c' D' : ℕ} {δ : ℝ} {Q' : Program}
    (X : Source G N) (Y : Source H N)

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
    ∃ (hu : G.SpanningForest U) (hv : H.SpanningForest V),
      let L := X.stage hu
      let R := Y.stage hv
      let Z := L.pair R
      let ys := PriceOrder.finalData Z (prog Q c) (scale D+4) A a w cert.forest
      ∃ t s, Reduction.PairRun Q c D 1 1 L R w t ∧ Assembles L R a w Q c D A t cert.forest ∧
        PriceOrder.Output Q' c' (max D' d) N ys A cert s ∧
        Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
        Real.log ((N : ℝ)+2)^j * (s : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro w step start i U V
  have hi : i < trialRounds N b A := by
    have := trialRounds_pos (show 0 < N by have := h.1; omega) b A
    unfold i
    omega
  obtain ⟨ts,htr,ht⟩ := Reduction.ordinary_trial X Y h hA a ha τ
  obtain ⟨hu,hv,hpair⟩ := htr ⟨i,hi⟩
  obtain ⟨_,_,hF,s,ho,hs⟩ :=
    PriceOrder.ordinary_trial hp hA a ha X Y (prog Q c) (scale D+4) τ cert hout
  refine ⟨hu,hv,ts ⟨i,hi⟩,s,hpair,?_,ho,?_,hs⟩
  · rw [hF]
    exact assembles (X.stage hu) (Y.stage hv) a w ha hpair
  · have hl : 0 ≤ Real.log ((N : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => (ts i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨i,hi⟩))
      (pow_nonneg hl j)).trans ht

end GraphicMI.Ram.PriceBuild
