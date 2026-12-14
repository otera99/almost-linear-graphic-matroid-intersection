/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Modified for GraphicMI. This extract uses the project's own namespace,
Mathlib on Lean 4.36, and direct cardinality arguments instead of the
upstream finset_card tactic. Source lines 143–1492 of
https://github.com/cslib-community/cslib-frontier/blob/daf6c077c15517c6b43f266234a8a2f6cae1515c/CslibFrontier/Foundations/Combinatorics/Matroid/NashWilliamsAndRadoTransversal.lean
See LICENSE in this directory for the Apache 2.0 license.
-/

module

public import GraphicMI.Cslib.Intersection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace GraphicMI.Cslib.Frank

open scoped BigOperators

universe u

/-! ### 1. Frank's (1981) pure-`ℤ` weighted matroid intersection -/

/-- `I` maximizes `∑ e ∈ J, w e` over all finite `M`-independent subsets `J : Finset E`. -/
@[expose] def IsWeightOpt {E : Type u} (M : Matroid E) (w : E → ℤ) (I : Finset E) : Prop :=
  M.Indep (I : Set E) ∧ ∀ J : Finset E, M.Indep (J : Set E) → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- `I` maximizes `∑ e ∈ J, w e` over all `k`-element `M`-independent subsets `J : Finset E`. -/
@[expose] def IsCardWeightOpt {E : Type u} (M : Matroid E) (w : E → ℤ) (k : ℕ)
    (I : Finset E) : Prop :=
  M.Indep (I : Set E) ∧ I.card = k ∧
    ∀ J : Finset E, M.Indep (J : Set E) → J.card = k → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- Maximum `w`-weight `max_{J ∈ ℐ(M)} ∑_{e ∈ J} w e` of a finite matroid `M` (attained by at
least `∅`, so `≥ 0`). -/
noncomputable def maxIndepWeight {E : Type u} (M : Matroid E) [M.Finite] (w : E → ℤ) : ℤ :=
  letI : DecidablePred fun J : Finset E => M.Indep (J : Set E) := Classical.decPred _
  (M.ground_finite.toFinset.powerset.filter fun J : Finset E => M.Indep (J : Set E)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      (Finset.coe_empty (α := E)).symm ▸ M.empty_indep⟩⟩
    fun J => ∑ e ∈ J, w e

/-- `maxIndepWeight M w` is at most `c` iff every `M`-independent `Finset` has `w`-weight at most
`c`. -/
theorem maxIndepWeight_le_iff {E : Type u} {M : Matroid E} [M.Finite] {w : E → ℤ} {c : ℤ} :
    maxIndepWeight M w ≤ c ↔ ∀ J : Finset E, M.Indep (J : Set E) → ∑ e ∈ J, w e ≤ c := by
  let _ : DecidablePred fun J : Finset E => M.Indep (J : Set E) := Classical.decPred _
  dsimp only [maxIndepWeight]
  refine Finset.sup'_le_iff _ _ |>.trans ⟨fun h J hJ => ?_, fun h J hJ => ?_⟩
  · refine h J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he => ?_, hJ⟩)
    exact M.ground_finite.mem_toFinset.mpr (hJ.subset_ground he)
  · exact h J (Finset.mem_filter.mp hJ).2

/-- Every `M`-independent `Finset` has `w`-weight at most `maxIndepWeight M w`. -/
theorem sum_le_maxIndepWeight {E : Type u} {M : Matroid E} [M.Finite] (w : E → ℤ)
    {J : Finset E} (hJ : M.Indep (J : Set E)) :
    ∑ e ∈ J, w e ≤ maxIndepWeight M w :=
  (maxIndepWeight_le_iff.mp le_rfl) J hJ

/-- If `I` is `w`-optimal in `M`, then `maxIndepWeight M w` equals `∑ e ∈ I, w e`. -/
theorem maxIndepWeight_eq_of_isWeightOpt {E : Type u} {M : Matroid E} [M.Finite] {w : E → ℤ}
    {I : Finset E} (hOpt : IsWeightOpt M w I) :
    maxIndepWeight M w = ∑ e ∈ I, w e :=
  le_antisymm (maxIndepWeight_le_iff.mpr hOpt.2) (sum_le_maxIndepWeight w hOpt.1)

private theorem sum_insert_erase_eq {α : Type*} [DecidableEq α] {S : Finset α}
    {x y : α} (hx : x ∈ S) (hy : y ∉ S) (w : α → ℤ) :
    ∑ e ∈ insert y (S.erase x), w e = w y - w x + ∑ e ∈ S, w e := by
  rw [Finset.sum_insert fun h => hy (Finset.mem_of_mem_erase h), ← Finset.add_sum_erase S w hx]
  ring

/-- Brualdi's symmetric exchange property for equal-cardinality finite independent sets. -/
private theorem brualdi_symm_exchange {E : Type u} [DecidableEq E]
    {M : Matroid E} {I J : Finset E} (hI : M.Indep (I : Set E)) (hJ : M.Indep (J : Set E))
    (hcard : I.card = J.card) {y : E} (hyJ : y ∈ J) (hyI : y ∉ I) :
    ∃ x ∈ I \ J,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) ∧
      M.Indep ((insert x (J.erase y) : Finset E) : Set E) := by
  have hJe : M.Indep ((J.erase y : Finset E) : Set E) :=
    hJ.subset (Finset.coe_subset.mpr (Finset.erase_subset y J))
  by_cases hy_ind : M.Indep (insert y (I : Set E))
  · have hlt : (J.erase y).card < I.card := by
      rw [Finset.card_erase_of_mem hyJ]
      have := Finset.card_pos.mpr ⟨y, hyJ⟩
      omega
    obtain ⟨x, hxI, hxJe, hx_ind⟩ := hJe.augment_finset hI hlt
    have hxJ : x ∉ J := fun hx => hxJe (Finset.mem_erase.mpr ⟨fun hxy => hyI (hxy ▸ hxI), hx⟩)
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩, ?_, by rwa [Finset.coe_insert]⟩
    rw [Finset.coe_insert]
    exact hy_ind.subset
      (Set.insert_subset_insert (Finset.coe_subset.mpr (Finset.erase_subset x I)))
  · have hy_cl : y ∈ M.closure (I : Set E) :=
      hI.mem_closure_iff'.mpr ⟨hJ.subset_ground hyJ, fun h => (hy_ind h).elim⟩
    have hC := hI.fundCircuit_isCircuit hy_cl hyI
    have hyC : y ∈ M.fundCircuit y (I : Set E) := M.mem_fundCircuit y _
    have hnot_sub :
        ¬ M.fundCircuit y (I : Set E) \ {y} ⊆ M.closure ((J.erase y : Finset E) : Set E) := by
      intro hsub
      have hy_cl_Je : y ∈ M.closure ((J.erase y : Finset E) : Set E) :=
        M.closure_subset_closure_of_subset_closure hsub
          ((hC.sdiff_singleton_isBasis hyC).subset_closure hyC)
      have hy_ins : M.Indep (insert y ((J.erase y : Finset E) : Set E)) := by
        rwa [← Finset.coe_insert, Finset.insert_erase hyJ]
      exact Finset.notMem_erase y J ((hJe.mem_closure_iff'.mp hy_cl_Je).2 hy_ins)
    obtain ⟨x, ⟨hxC, hxy⟩, hx_ncl⟩ := Set.not_subset.mp hnot_sub
    have hxI : x ∈ I :=
      (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert y (I : Set E) hxC)).resolve_left hxy
    obtain ⟨hx_ind, hx_not_Je⟩ := (hJe.notMem_closure_iff (hI.subset_ground hxI)).mp hx_ncl
    have hxJ : x ∉ J := fun hx => hx_not_Je (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩, ?_, by rwa [Finset.coe_insert]⟩
    rw [Finset.coe_insert, Finset.coe_erase, Set.insert_sdiff_singleton_comm (Ne.symm hxy)]
    exact (hI.mem_fundCircuit_iff hy_cl hyI).mp hxC

/-- Rado–Edmonds local single-swap optimality criterion for fixed-cardinality `k`. -/
private theorem isCardWeightOpt_of_forall_swap {E : Type u} [DecidableEq E]
    (M : Matroid E) (w : E → ℤ) {I : Finset E} (hI : M.Indep (I : Set E))
    (hswap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → w y ≤ w x) :
    IsCardWeightOpt M w I.card I := by
  refine ⟨hI, rfl, ?_⟩
  suffices ∀ (d : ℕ) (J : Finset E), M.Indep (J : Set E) → J.card = I.card → (J \ I).card = d →
      ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e by
    intro J hJ hJcard
    exact this (J \ I).card J hJ hJcard rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro J hJ hJcard hd
    by_cases hne : (J \ I).Nonempty
    · obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_sdiff] at hy
      obtain ⟨x, hx, hsw1, hsw2⟩ := brualdi_symm_exchange hI hJ hJcard.symm hy.left hy.right
      rw [Finset.mem_sdiff] at hx
      have hw_le : w y ≤ w x := hswap x hx.left y hy.right hsw1
      let J' := insert x (J.erase y)
      have hJ'_card : J'.card = I.card := by
        dsimp only [J']
        rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hx.right),
          Finset.card_erase_add_one hy.left, hJcard]
      have hJ'_sdiff : J' \ I = (J \ I).erase y := by
        ext z
        simp only [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzy, hzJ⟩, hzI⟩
          · exact absurd hx.left hzI
          · exact ⟨hzy, hzJ, hzI⟩
        · rintro ⟨hzy, hzJ, hzI⟩
          exact ⟨Or.inr ⟨hzy, hzJ⟩, hzI⟩
      have hd' : (J' \ I).card < d := by
        rw [← hd, hJ'_sdiff]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr hy)
      have hrec := ih (J' \ I).card hd' J' hsw2 hJ'_card rfl
      have hsum := sum_insert_erase_eq hy.left hx.right w
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hJI : J = I := Finset.eq_of_subset_of_card_le hne (by omega)
      rw [hJI]

/-- Shared `(k + 1)`-optimality step from `k`-swap optimality on `I` and source bound `c`. -/
private theorem isCardWeightOpt_succ_of_swap_and_source {E : Type u} [DecidableEq E]
    (M : Matroid E) (u : E → ℤ) (c : ℤ) {I J : Finset E} {yStar : E}
    (hI : M.Indep (I : Set E))
    (hswap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → u y ≤ u x)
    (hsrc : ∀ y ∉ I, M.Indep ((insert y I : Finset E) : Set E) → u y ≤ c)
    (hJ_card : J.card = I.card)
    (hJ_sum : ∑ e ∈ J, u e = ∑ e ∈ I, u e)
    (hyJ : yStar ∉ J) (hy_ind : M.Indep ((insert yStar J : Finset E) : Set E))
    (hy_wt : u yStar = c) :
    IsCardWeightOpt M u (I.card + 1) (insert yStar J) := by
  have hI_opt := isCardWeightOpt_of_forall_swap M u hI hswap
  refine ⟨hy_ind, by rw [Finset.card_insert_of_notMem hyJ, hJ_card], ?_⟩
  intro K hK hK_card
  obtain ⟨z, hzK, hzI, hz_ind⟩ := hI.augment_finset hK (by omega)
  have huz : u z ≤ c := hsrc z hzI (by rwa [Finset.coe_insert])
  have hKe_ind : M.Indep ((K.erase z : Finset E) : Set E) :=
    hK.subset (Finset.coe_subset.mpr (Finset.erase_subset z K))
  have hKe_card : (K.erase z).card = I.card := by
    rw [Finset.card_erase_of_mem hzK]
    omega
  have hKe_le := hI_opt.right.right (K.erase z) hKe_ind hKe_card
  have hsumK : ∑ e ∈ K, u e = u z + ∑ e ∈ K.erase z, u e :=
    (Finset.add_sum_erase K u hzK).symm
  have hsumIns : ∑ e ∈ insert yStar J, u e = u yStar + ∑ e ∈ J, u e :=
    Finset.sum_insert hyJ
  linarith

/-- Sorted-pair Krogdahl exchange helper: given a weight-tight family of swaps `(x i, y i)`
whose zero-slack forward chords are forbidden in increasing `tieKey`, sorting lexicographically by
`(u (x i), tieKey i)` eliminates all forward chords of any slack and delegates to
`indep_exchange_chain`. -/
private theorem krogdahl_weighted_sorted_exchange {E : Type u} [DecidableEq E]
    (M : Matroid E) (u : E → ℤ) {I : Finset E} {y₀ : E}
    (hy₀_ind : M.Indep ((insert y₀ I : Finset E) : Set E))
    (hswap_le : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → u y ≤ u x)
    {t : ℕ} (x y : Fin t → E) (tieKey : Fin t → ℤ)
    (htie_inj : Function.Injective tieKey)
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxI : ∀ i : Fin t, x i ∈ I) (hy_not : ∀ i : Fin t, y i ∉ insert y₀ I)
    (hy_dep : ∀ i : Fin t, ¬ M.Indep ((insert (y i) I : Finset E) : Set E))
    (hdiag : ∀ i : Fin t, M.Indep ((insert (y i) (I.erase (x i)) : Finset E) : Set E))
    (htight : ∀ i : Fin t, u (x i) = u (y i))
    (hno_zero_chord : ∀ i j : Fin t, u (x i) = u (x j) → tieKey i < tieKey j →
      ¬ M.Indep ((insert (y j) (I.erase (x i)) : Finset E) : Set E)) :
    M.Indep (((insert y₀ I \ Finset.univ.image x) ∪ Finset.univ.image y : Finset E) : Set E) := by
  let key (i : Fin t) : ℤ ×ₗ ℤ := toLex (u (x i), tieKey i)
  have hkey_inj : Function.Injective key := fun _ _ hab =>
    htie_inj (congrArg (fun p : ℤ ×ₗ ℤ => (ofLex p).2) hab)
  let π : Equiv.Perm (Fin t) := Tuple.sort key
  have hπ_mono : StrictMono (key ∘ π) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp π.injective)
  have himg_comp : ∀ (f : Fin t → E), Finset.univ.image (f ∘ π) = Finset.univ.image f := fun f => by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact (π.surjective.exists (p := fun i => f i = e)).symm
  have hchord : ∀ a b : Fin t, a < b →
      ¬ M.Indep ((insert (y (π b)) (I.erase (x (π a))) : Finset E) : Set E) := by
    intro a b hab hind
    have hyb : y (π b) ∉ I := fun h => hy_not (π b) (Finset.mem_insert_of_mem h)
    have hsw := htight (π b) ▸ hswap_le (x (π a)) (hxI (π a)) (y (π b)) hyb hind
    rcases Prod.Lex.toLex_lt_toLex.mp (hπ_mono hab) with hlt | ⟨hw_eq, htie⟩
    · omega
    · exact hno_zero_chord (π a) (π b) hw_eq htie hind
  simpa only [himg_comp] using indep_exchange_chain (x := x ∘ π) (y := y ∘ π) hy₀_ind
    (fun a => hxI (π a)) (hx_inj.comp π.injective)
    (fun a => hy_not (π a)) (hy_inj.comp π.injective)
    (fun a => hy_dep (π a)) (fun a => hdiag (π a)) hchord

/-- Single-element extensions of `I` in `M`: `{y ∉ I | M.Indep ↑(insert y I)}`. -/
private noncomputable def extSet {E : Type u} [Fintype E] [DecidableEq E]
    (M : Matroid E) (I : Finset E) : Finset E :=
  letI : DecidablePred fun y : E => M.Indep ((insert y I : Finset E) : Set E) :=
    Classical.decPred _
  (Finset.univ \ I).filter fun y => M.Indep ((insert y I : Finset E) : Set E)

private theorem mem_extSet {E : Type u} [Fintype E] [DecidableEq E]
    {M : Matroid E} {I : Finset E} {y : E} :
    y ∈ extSet M I ↔ y ∉ I ∧ M.Indep ((insert y I : Finset E) : Set E) := by
  let _ : DecidablePred fun y : E => M.Indep ((insert y I : Finset E) : Set E) :=
    Classical.decPred _
  simp only [extSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]

private abbrev WalkCode (E : Type u) [Fintype E] : Type u :=
  Σ m : Fin (Fintype.card E), Fin (m.val + 1) → E

private def wVert {E : Type u} [Fintype E] (p : WalkCode E) (r : ℕ) : E :=
  if hr : r < p.fst.val + 1 then p.snd ⟨r, hr⟩ else p.snd 0

private theorem wVert_lt {E : Type u} [Fintype E] (p : WalkCode E) {r : ℕ}
    (hr : r ≤ p.fst.val) : wVert p r = p.snd ⟨r, Nat.lt_succ_of_le hr⟩ := by
  unfold wVert
  have hr' : r < p.fst.val + 1 := Nat.lt_succ_of_le hr
  simp only [hr', ↓reduceDIte]

private def walkEnd {E : Type u} [Fintype E] (p : WalkCode E) : E :=
  wVert p p.fst.val

private def walkPrefix {E : Type u} [Fintype E] (p : WalkCode E) (j : ℕ)
    (hj : j ≤ p.fst.val) : WalkCode E :=
  ⟨⟨j, lt_of_le_of_lt hj p.fst.isLt⟩,
    fun r => p.snd ⟨r.val, lt_of_lt_of_le r.isLt (Nat.add_le_add_right hj 1)⟩⟩

private theorem wVert_walkPrefix {E : Type u} [Fintype E] (p : WalkCode E) {j : ℕ}
    (hj : j ≤ p.fst.val) {r : ℕ} (hr : r ≤ j) :
    wVert (walkPrefix p j hj) r = wVert p r := by
  rw [wVert_lt (walkPrefix p j hj) hr, wVert_lt p (hr.trans hj)]
  rfl

private def exchArc {E : Type u} [DecidableEq E]
    (M₁ M₂ : Matroid E) (I : Finset E) (u v : E) : Prop :=
  (u ∈ I ∧ v ∉ I ∧ M₁.Indep ((insert v (I.erase u) : Finset E) : Set E)) ∨
    (u ∉ I ∧ v ∈ I ∧ M₂.Indep ((insert u (I.erase v) : Finset E) : Set E))

private def exchArcCost {E : Type u} [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (u v : E) : ℤ :=
  if u ∈ I then w₁ u - w₁ v else w₂ v - w₂ u

private theorem exchArcCost_of_mem {E : Type u} [DecidableEq E]
    {I : Finset E} {w₁ w₂ : E → ℤ} {u v : E} (hu : u ∈ I) :
    exchArcCost I w₁ w₂ u v = w₁ u - w₁ v := by
  simp only [exchArcCost, hu, ↓reduceIte]

private theorem exchArcCost_of_notMem {E : Type u} [DecidableEq E]
    {I : Finset E} {w₁ w₂ : E → ℤ} {u v : E} (hu : u ∉ I) :
    exchArcCost I w₁ w₂ u v = w₂ v - w₂ u := by
  simp only [exchArcCost, hu, ↓reduceIte]

private def isSimpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : Matroid E) (I X₁ : Finset E) (p : WalkCode E) : Prop :=
  Function.Injective p.snd ∧
    wVert p 0 ∈ X₁ ∧
    ∀ i ∈ Finset.range p.fst.val, exchArc M₁ M₂ I (wVert p i) (wVert p (i + 1))

private theorem isSimpleExchWalk_inj {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I X₁ : Finset E} {p : WalkCode E}
    (hp : isSimpleExchWalk M₁ M₂ I X₁ p) {a b : ℕ}
    (ha : a ≤ p.fst.val) (hb : b ≤ p.fst.val) (heq : wVert p a = wVert p b) :
    a = b := by
  rw [wVert_lt p ha, wVert_lt p hb] at heq
  exact Fin.val_eq_of_eq (hp.left heq)

private def exchWalkCost {E : Type u} [Fintype E] [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ : ℤ) (p : WalkCode E) : ℤ :=
  (m₁ - w₁ (wVert p 0)) +
    ∑ i ∈ Finset.range p.fst.val, exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1))

private def augWalkCost {E : Type u} [Fintype E] [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ m₂ : ℤ) (p : WalkCode E) : ℤ :=
  exchWalkCost I w₁ w₂ m₁ p + (m₂ - w₂ (walkEnd p))

/-- Bundle certifying that `p` is a minimum-cost, and among those minimum-length, simple
augmenting walk from `extSet M₁ I` to `extSet M₂ I`. -/
private structure IsMinAugWalk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : Matroid E) (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ m₂ : ℤ)
    (p : WalkCode E) : Prop where
  valid : isSimpleExchWalk M₁ M₂ I (extSet M₁ I) p
  end_mem : walkEnd p ∈ extSet M₂ I
  min_cost : ∀ q : WalkCode E, isSimpleExchWalk M₁ M₂ I (extSet M₁ I) q →
    walkEnd q ∈ extSet M₂ I → augWalkCost I w₁ w₂ m₁ m₂ p ≤ augWalkCost I w₁ w₂ m₁ m₂ q
  min_len : ∀ q : WalkCode E, isSimpleExchWalk M₁ M₂ I (extSet M₁ I) q →
    walkEnd q ∈ extSet M₂ I → augWalkCost I w₁ w₂ m₁ m₂ q = augWalkCost I w₁ w₂ m₁ m₂ p →
    p.fst.val ≤ q.fst.val

private theorem exchWalkCost_walkPrefix_eq {E : Type u} [Fintype E] [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ : ℤ) (p : WalkCode E) {j : ℕ} (hj : j ≤ p.fst.val) :
    exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) =
      (m₁ - w₁ (wVert p 0)) +
        ∑ i ∈ Finset.range j, exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1)) := by
  unfold exchWalkCost
  rw [wVert_walkPrefix p hj (Nat.zero_le j)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i < j := Finset.mem_range.mp hi
  rw [wVert_walkPrefix p hj (Nat.le_of_lt hij), wVert_walkPrefix p hj (by omega)]

private theorem exchWalkCost_walkPrefix_zero {E : Type u} [Fintype E] [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ : ℤ) (p : WalkCode E) :
    exchWalkCost I w₁ w₂ m₁ (walkPrefix p 0 (Nat.zero_le _)) = m₁ - w₁ (wVert p 0) := by
  rw [exchWalkCost_walkPrefix_eq, Finset.range_zero, Finset.sum_empty, add_zero]

private theorem exchWalkCost_walkPrefix_succ {E : Type u} [Fintype E] [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ : ℤ) (p : WalkCode E) {r : ℕ} (hr : r < p.fst.val) :
    exchWalkCost I w₁ w₂ m₁ (walkPrefix p (r + 1) hr) =
      exchWalkCost I w₁ w₂ m₁ (walkPrefix p r (Nat.le_of_lt hr)) +
        exchArcCost I w₁ w₂ (wVert p r) (wVert p (r + 1)) := by
  rw [exchWalkCost_walkPrefix_eq, exchWalkCost_walkPrefix_eq, Finset.sum_range_succ, add_assoc]

private theorem isCardWeightOpt_swap_le {E : Type u} [DecidableEq E]
    {M : Matroid E} {w : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt : IsCardWeightOpt M w k I) {x y : E} (hxI : x ∈ I) (hyI : y ∉ I)
    (hind : M.Indep ((insert y (I.erase x) : Finset E) : Set E)) : w y ≤ w x := by
  have hcard : (insert y (I.erase x)).card = k := by
    rw [Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase hyI),
      Finset.card_erase_add_one hxI, hOpt.right.left]
  have hle := hOpt.right.right (insert y (I.erase x)) hind hcard
  have hs1 : ∑ e ∈ insert y (I.erase x), w e = w y + ∑ e ∈ I.erase x, w e :=
    Finset.sum_insert fun h => hyI (Finset.mem_of_mem_erase h)
  have hs2 : ∑ e ∈ I, w e = w x + ∑ e ∈ I.erase x, w e :=
    (Finset.add_sum_erase I w hxI).symm
  linarith

private theorem exchArcCost_nonneg {E : Type u} [DecidableEq E]
    {M₁ M₂ : Matroid E} {I : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {u v : E} (harc : exchArc M₁ M₂ I u v) :
    0 ≤ exchArcCost I w₁ w₂ u v := by
  rcases harc with ⟨huI, hvI, hind₁⟩ | ⟨huI, hvI, hind₂⟩
  · rw [exchArcCost_of_mem huI]
    linarith [isCardWeightOpt_swap_le hOpt₁ huI hvI hind₁]
  · rw [exchArcCost_of_notMem huI]
    linarith [isCardWeightOpt_swap_le hOpt₂ hvI huI hind₂]

private theorem exchWalkCost_nonneg {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    (hX₁_ne : (extSet M₁ I).Nonempty)
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I (extSet M₁ I) p) :
    0 ≤ exchWalkCost I w₁ w₂ ((extSet M₁ I).sup' hX₁_ne w₁) p := by
  have h0 : w₁ (wVert p 0) ≤ (extSet M₁ I).sup' hX₁_ne w₁ := Finset.le_sup' w₁ hp.2.1
  have hsum : 0 ≤ ∑ i ∈ Finset.range p.fst.val,
      exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1)) :=
    Finset.sum_nonneg fun i hi => exchArcCost_nonneg hOpt₁ hOpt₂ (hp.2.2 i hi)
  unfold exchWalkCost
  linarith

private theorem walkPrefix_valid_and_cost {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ} {m₁ : ℤ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I X₁ p)
    {j : ℕ} (hj : j ≤ p.fst.val) :
    isSimpleExchWalk M₁ M₂ I X₁ (walkPrefix p j hj) ∧
      walkEnd (walkPrefix p j hj) = wVert p j ∧
      exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) +
        (∑ t ∈ Finset.range (p.fst.val - j),
          exchArcCost I w₁ w₂ (wVert p (j + t)) (wVert p (j + t + 1))) =
        exchWalkCost I w₁ w₂ m₁ p ∧
      exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) ≤ exchWalkCost I w₁ w₂ m₁ p := by
  have hvalid : isSimpleExchWalk M₁ M₂ I X₁ (walkPrefix p j hj) :=
    ⟨fun _ _ hab => by have hval := Fin.val_eq_of_eq (hp.left hab); exact Fin.ext hval,
      by rw [wVert_walkPrefix p hj (Nat.zero_le j)]; exact hp.right.left,
      fun i hi => by
        have hij : i < j := Finset.mem_range.mp hi
        rw [wVert_walkPrefix p hj (Nat.le_of_lt hij), wVert_walkPrefix p hj (by omega)]
        exact hp.right.right i (Finset.mem_range.mpr (lt_of_lt_of_le hij hj))⟩
  have hsplit : exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) +
      (∑ t ∈ Finset.range (p.fst.val - j),
        exchArcCost I w₁ w₂ (wVert p (j + t)) (wVert p (j + t + 1))) =
      exchWalkCost I w₁ w₂ m₁ p := by
    rw [exchWalkCost_walkPrefix_eq]
    unfold exchWalkCost
    rw [add_assoc]
    congr 1
    conv_rhs => rw [← Nat.add_sub_of_le hj, Finset.sum_range_add]
  have hnn : 0 ≤ ∑ t ∈ Finset.range (p.fst.val - j),
      exchArcCost I w₁ w₂ (wVert p (j + t)) (wVert p (j + t + 1)) :=
    Finset.sum_nonneg fun t ht => exchArcCost_nonneg hOpt₁ hOpt₂
      (hp.right.right (j + t) (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)))
  exact ⟨hvalid, wVert_walkPrefix p hj (le_refl j), hsplit, by linarith⟩

private theorem extend_simpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ} {m₁ : ℤ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I X₁ p)
    {w : E} (harc : exchArc M₁ M₂ I (walkEnd p) w) :
    ∃ q : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ q ∧ walkEnd q = w ∧
      exchWalkCost I w₁ w₂ m₁ q ≤
        exchWalkCost I w₁ w₂ m₁ p + exchArcCost I w₁ w₂ (walkEnd p) w := by
  by_cases hex : ∃ j ∈ Finset.range (p.fst.val + 1), wVert p j = w
  · obtain ⟨j, hj_mem, hj_eq⟩ := hex
    have hj : j ≤ p.fst.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    obtain ⟨hq, hend, _, hcost⟩ := walkPrefix_valid_and_cost hOpt₁ hOpt₂ hp hj
    have hnn := exchArcCost_nonneg hOpt₁ hOpt₂ harc
    exact ⟨walkPrefix p j hj, hq, hend.trans hj_eq, by linarith⟩
  · have hnot_mem : ∀ j : Fin (p.fst.val + 1), p.snd j ≠ w := fun j hj_eq =>
      hex ⟨j.val, Finset.mem_range.mpr j.isLt, by
        rw [wVert_lt p (Nat.lt_succ_iff.mp j.isLt)]; exact hj_eq⟩
    let g : Fin (p.fst.val + 2) → E := fun r =>
      if hr : r.val < p.fst.val + 1 then p.snd ⟨r.val, hr⟩ else w
    have hg_inj : Function.Injective g := by
      intro a b hab
      by_cases ha : a.val < p.fst.val + 1 <;> by_cases hb : b.val < p.fst.val + 1 <;>
        simp only [g, ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (Fin.mk.inj (hp.left hab))
      · exact absurd hab (hnot_mem ⟨a.val, ha⟩)
      · exact absurd hab.symm (hnot_mem ⟨b.val, hb⟩)
      · exact Fin.ext (by omega)
    have hcard_le : p.fst.val + 2 ≤ Fintype.card E := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
    let q : WalkCode E := ⟨⟨p.fst.val + 1, by omega⟩, g⟩
    have hwq_le : ∀ {r : ℕ}, r ≤ p.fst.val → wVert q r = wVert p r := by
      intro r hr
      rw [wVert_lt q (by change r ≤ p.fst.val + 1; omega), wVert_lt p hr]
      have hr' : r < p.fst.val + 1 := Nat.lt_succ_of_le hr
      simp only [q, g, hr', ↓reduceDIte]
    have hwq_end : wVert q (p.fst.val + 1) = w := by
      rw [wVert_lt q (le_refl (p.fst.val + 1))]
      simp only [q, g, lt_irrefl, ↓reduceDIte]
    have hq_valid : isSimpleExchWalk M₁ M₂ I X₁ q :=
      ⟨hg_inj, by rw [hwq_le (Nat.zero_le _)]; exact hp.right.left, fun i hi => by
        have hi_lt : i < p.fst.val + 1 := Finset.mem_range.mp hi
        by_cases hip : i < p.fst.val
        · rw [hwq_le (Nat.le_of_lt hip), hwq_le (by omega)]
          exact hp.right.right i (Finset.mem_range.mpr hip)
        · rw [show i = p.fst.val by omega, hwq_le (le_refl _), hwq_end]
          exact harc⟩
    have hq_cost : exchWalkCost I w₁ w₂ m₁ q =
        exchWalkCost I w₁ w₂ m₁ p + exchArcCost I w₁ w₂ (walkEnd p) w := by
      unfold exchWalkCost
      change (m₁ - w₁ (wVert q 0)) + ∑ i ∈ Finset.range (p.fst.val + 1), _ = _
      rw [hwq_le (Nat.zero_le _), Finset.sum_range_succ, hwq_le (le_refl _), hwq_end, ← add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      have hip : i < p.fst.val := Finset.mem_range.mp hi
      rw [hwq_le (Nat.le_of_lt hip), hwq_le (by omega)]
    exact ⟨q, hq_valid, hwq_end, hq_cost.le⟩

private theorem exists_zero_simpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {m₁ : ℤ}
    {y : E} (hy : y ∈ X₁) :
    ∃ p₀ : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ p₀ ∧ walkEnd p₀ = y ∧
      exchWalkCost I w₁ w₂ m₁ p₀ = m₁ - w₁ y := by
  let p₀ : WalkCode E := ⟨⟨0, Fintype.card_pos_iff.mpr ⟨y⟩⟩, fun _ => y⟩
  have hp₀ : isSimpleExchWalk M₁ M₂ I X₁ p₀ :=
    ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; dsimp only [p₀] at *; omega),
      by rw [wVert_lt p₀ (le_refl 0)]; exact hy,
      fun _ hi => absurd (Finset.mem_range.mp hi) (Nat.not_lt_zero _)⟩
  refine ⟨p₀, hp₀, wVert_lt p₀ (le_refl 0), ?_⟩
  unfold exchWalkCost
  change (m₁ - w₁ (wVert p₀ 0)) + ∑ i ∈ Finset.range 0, _ = _
  rw [wVert_lt p₀ (le_refl 0), Finset.range_zero, Finset.sum_empty, add_zero]

private def shortcutIdx (a b r : ℕ) : ℕ :=
  if r ≤ a then r else r + (b - a - 1)

private theorem shortcutIdx_step {a b i : ℕ} (hab : a + 1 < b) :
    (i < a ∧ shortcutIdx a b i = i ∧ shortcutIdx a b (i + 1) = i + 1) ∨
    (i = a ∧ shortcutIdx a b i = a ∧ shortcutIdx a b (i + 1) = b) ∨
    (a < i ∧ shortcutIdx a b i = i + (b - a - 1) ∧
      shortcutIdx a b (i + 1) = i + (b - a - 1) + 1) := by
  unfold shortcutIdx
  split_ifs <;> omega

private theorem exists_shortcut_simpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {m₁ : ℤ}
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I X₁ p)
    {a b : ℕ} (hab : a + 1 < b) (hb_le : b ≤ p.fst.val)
    (harc_ab : exchArc M₁ M₂ I (wVert p a) (wVert p b))
    {delta : E → ℤ}
    (hstep : ∀ {r : ℕ}, r < p.fst.val →
      delta (wVert p (r + 1)) - delta (wVert p r) =
        exchArcCost I w₁ w₂ (wVert p r) (wVert p (r + 1)))
    (heq_ab : delta (wVert p a) + exchArcCost I w₁ w₂ (wVert p a) (wVert p b) =
      delta (wVert p b)) :
    ∃ q : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ q ∧ walkEnd q = walkEnd p ∧
      exchWalkCost I w₁ w₂ m₁ q = exchWalkCost I w₁ w₂ m₁ p ∧ q.fst.val < p.fst.val := by
  let newLen : ℕ := p.fst.val - (b - a) + 1
  have hnew_lt : newLen < p.fst.val := by omega
  have hidx_le : ∀ {r : ℕ}, r ≤ newLen → shortcutIdx a b r ≤ p.fst.val := fun hr => by
    unfold shortcutIdx; split_ifs <;> omega
  let q : WalkCode E := ⟨⟨newLen, lt_trans hnew_lt p.fst.isLt⟩,
    fun r => wVert p (shortcutIdx a b r.val)⟩
  have hwq : ∀ {r : ℕ}, r ≤ newLen → wVert q r = wVert p (shortcutIdx a b r) :=
    fun hr => wVert_lt q hr
  have hq0 : wVert q 0 = wVert p 0 := by
    rw [hwq (Nat.zero_le _)]; simp only [shortcutIdx, Nat.zero_le, ↓reduceIte]
  have hq_valid : isSimpleExchWalk M₁ M₂ I X₁ q := by
    refine ⟨fun u v huv => ?_, by rw [hq0]; exact hp.right.left, fun i hi => ?_⟩
    · have hidx_eq := isSimpleExchWalk_inj hp
        (hidx_le (Nat.lt_succ_iff.mp u.isLt)) (hidx_le (Nat.lt_succ_iff.mp v.isLt)) huv
      unfold shortcutIdx at hidx_eq
      split_ifs at hidx_eq <;> exact Fin.ext (by omega)
    · have hi_lt : i < newLen := Finset.mem_range.mp hi
      rw [hwq (Nat.le_of_lt hi_lt), hwq (by omega)]
      rcases shortcutIdx_step hab (i := i) with ⟨hia, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨hai, h1, h2⟩ <;>
        rw [h1, h2]
      · exact hp.right.right i (Finset.mem_range.mpr (by omega))
      · exact harc_ab
      · exact hp.right.right (i + (b - a - 1)) (Finset.mem_range.mpr (by omega))
  have hq_end : walkEnd q = walkEnd p := by
    change wVert q newLen = wVert p p.fst.val
    rw [hwq (le_refl _), show shortcutIdx a b newLen = p.fst.val by
      unfold shortcutIdx; split_ifs <;> omega]
  have hq_step : ∀ i ∈ Finset.range newLen,
      exchArcCost I w₁ w₂ (wVert q i) (wVert q (i + 1)) =
        delta (wVert q (i + 1)) - delta (wVert q i) := by
    intro i hi
    have hi_lt : i < newLen := Finset.mem_range.mp hi
    rw [hwq (Nat.le_of_lt hi_lt), hwq (by omega)]
    rcases shortcutIdx_step hab (i := i) with ⟨hia, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨hai, h1, h2⟩ <;>
      rw [h1, h2]
    · exact (hstep (by omega)).symm
    · linarith
    · exact (hstep (by omega)).symm
  have hq_cost : exchWalkCost I w₁ w₂ m₁ q = exchWalkCost I w₁ w₂ m₁ p := by
    unfold exchWalkCost
    rw [hq0]
    congr 1
    calc ∑ i ∈ Finset.range newLen, exchArcCost I w₁ w₂ (wVert q i) (wVert q (i + 1))
        = delta (walkEnd q) - delta (wVert q 0) := by
          rw [Finset.sum_congr rfl hq_step, Finset.sum_range_sub (fun r => delta (wVert q r))]; rfl
      _ = delta (walkEnd p) - delta (wVert p 0) := by rw [hq_end, hq0]
      _ = ∑ i ∈ Finset.range p.fst.val, exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1)) := by
          rw [Finset.sum_congr rfl fun i hi => (hstep (Finset.mem_range.mp hi)).symm,
            Finset.sum_range_sub (fun r => delta (wVert p r))]; rfl
  exact ⟨q, hq_valid, hq_end, hq_cost, hnew_lt⟩

/-- Combines sorted chordless simultaneous exchange with single-element source augmentation to
certify `(k + 1)`-weight-optimality of `(I \ image xSeq) ∪ image ySeq`. -/
private theorem isCardWeightOpt_succ_of_swap_partition {E : Type u} [DecidableEq E]
    (M : Matroid E) (w' : E → ℤ) (m : ℤ) {k t : ℕ} {I : Finset E}
    (hI : M.Indep (I : Set E)) (hI_card : I.card = k)
    (hw'_swap : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → w' y ≤ w' x)
    (hw'_X : ∀ y ∉ I, M.Indep ((insert y I : Finset E) : Set E) → w' y ≤ m)
    {xSeq : Fin t → E} {ySeq : Fin (t + 1) → E}
    (hxSeq_inj : Function.Injective xSeq) (hySeq_inj : Function.Injective ySeq)
    (hxSeq_I : ∀ i : Fin t, xSeq i ∈ I) (hySeq_notI : ∀ j : Fin (t + 1), ySeq j ∉ I)
    {i₀ : Fin (t + 1)} {emb : Fin t → Fin (t + 1)} (tieKey : Fin t → ℤ)
    (htie_inj : Function.Injective tieKey)
    (hemb_inj : Function.Injective emb) (hemb_ne : ∀ i : Fin t, emb i ≠ i₀)
    (hemb_cover : ∀ j : Fin (t + 1), j = i₀ ∨ ∃ i : Fin t, emb i = j)
    (hdiag : ∀ i : Fin t,
      M.Indep ((insert (ySeq (emb i)) (I.erase (xSeq i)) : Finset E) : Set E))
    (hno_zero_chord : ∀ i j : Fin t, w' (xSeq i) = w' (xSeq j) → tieKey i < tieKey j →
      ¬ M.Indep ((insert (ySeq (emb j)) (I.erase (xSeq i)) : Finset E) : Set E))
    (hy_not_X : ∀ i : Fin t, ¬ M.Indep ((insert (ySeq (emb i)) I : Finset E) : Set E))
    (hy₀_ind : M.Indep ((insert (ySeq i₀) I : Finset E) : Set E))
    (hw'_tight : ∀ i : Fin t, w' (xSeq i) = w' (ySeq (emb i)))
    (hw'_y₀ : w' (ySeq i₀) = m) :
    IsCardWeightOpt M w' (k + 1) ((I \ Finset.univ.image xSeq) ∪ Finset.univ.image ySeq) := by
  let J := (I \ Finset.univ.image xSeq) ∪ Finset.univ.image (ySeq ∘ emb)
  have hy₀_not_J : ySeq i₀ ∉ J := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact hySeq_notI i₀ (Finset.mem_sdiff.mp h1).left
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      exact hemb_ne i (hySeq_inj hi)
  have hI'_eq : insert (ySeq i₀) J =
      (I \ Finset.univ.image xSeq) ∪ Finset.univ.image ySeq := by
    ext z
    simp only [J, Function.comp_apply, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | h | ⟨i, rfl⟩)
      · exact Or.inr ⟨i₀, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨emb i, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases hemb_cover j with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have hx_sub_I : Finset.univ.image xSeq ⊆ I := fun _ hz => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hxSeq_I i
  have hdisj_J : Disjoint (I \ Finset.univ.image xSeq) (Finset.univ.image (ySeq ∘ emb)) :=
    Finset.disjoint_left.mpr fun _ hz1 hz2 => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
      exact hySeq_notI (emb i) (Finset.mem_sdiff.mp hz1).left
  have hJ_card : J.card = I.card := by
    have hx_card : (Finset.univ.image xSeq).card = t := by
      rw [Finset.card_image_of_injective _ hxSeq_inj, Finset.card_fin]
    have hy_card : (Finset.univ.image (ySeq ∘ emb)).card = t := by
      rw [Finset.card_image_of_injective _ (hySeq_inj.comp hemb_inj), Finset.card_fin]
    unfold J
    rw [Finset.card_union_of_disjoint hdisj_J, hy_card]
    simpa only [hx_card] using Finset.card_sdiff_add_card_eq_card hx_sub_I
  have hI'_ind : M.Indep ((insert (ySeq i₀) J : Finset E) : Set E) := by
    have hchain := krogdahl_weighted_sorted_exchange M w' hy₀_ind hw'_swap
      xSeq (ySeq ∘ emb) tieKey htie_inj hxSeq_inj (hySeq_inj.comp hemb_inj) hxSeq_I
      (fun i hm => (Finset.mem_insert.mp hm).elim
        (fun heq => hemb_ne i (hySeq_inj heq)) (hySeq_notI (emb i)))
      hy_not_X hdiag hw'_tight hno_zero_chord
    have hy₀_not_x : ySeq i₀ ∉ Finset.univ.image xSeq := fun h => hySeq_notI i₀ (hx_sub_I h)
    rwa [Finset.insert_sdiff_of_notMem I hy₀_not_x, Finset.insert_union] at hchain
  have hsum_J : ∑ e ∈ J, w' e = ∑ e ∈ I, w' e := by
    rw [Finset.sum_union hdisj_J, ← Finset.sum_sdiff hx_sub_I,
      Finset.sum_image (fun _ _ _ _ h => (hySeq_inj.comp hemb_inj) h),
      Finset.sum_image (fun _ _ _ _ h => hxSeq_inj h)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hw'_tight i).symm
  rw [← hI'_eq, ← hI_card]
  exact isCardWeightOpt_succ_of_swap_and_source M w' m hI hw'_swap hw'_X
    hJ_card hsum_J hy₀_not_J hI'_ind hw'_y₀

/-- Extending a simple exchange walk `q` ending at `wVert pStar r` along the suffix of `pStar`
produces a simple exchange walk to `walkEnd pStar` whose cost increases by at most the suffix arc
costs of `pStar`. -/
private theorem exchWalk_suffix_extend {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {m₁ : ℤ} {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {pStar : WalkCode E} (hpStar_val : isSimpleExchWalk M₁ M₂ I X₁ pStar) :
    ∀ (rem r : ℕ), r + rem = pStar.fst.val →
      ∀ (q : WalkCode E), isSimpleExchWalk M₁ M₂ I X₁ q → walkEnd q = wVert pStar r →
      ∃ q' : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ q' ∧ walkEnd q' = walkEnd pStar ∧
        exchWalkCost I w₁ w₂ m₁ q' ≤ exchWalkCost I w₁ w₂ m₁ q +
          ∑ s ∈ Finset.range rem,
            exchArcCost I w₁ w₂ (wVert pStar (r + s)) (wVert pStar (r + s + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro r hr q hqv hqend
    rw [Nat.add_zero] at hr; subst hr
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨q, hqv, hqend, le_refl _⟩
  | succ m ihm =>
    intro r hr q hqv hqend
    have harc_r : exchArc M₁ M₂ I (walkEnd q) (wVert pStar (r + 1)) :=
      hqend.symm ▸ hpStar_val.right.right r (Finset.mem_range.mpr (by omega))
    obtain ⟨q₁, hq₁v, hq₁end, hq₁cost⟩ := extend_simpleExchWalk hOpt₁ hOpt₂ hqv harc_r
    obtain ⟨q', hq'v, hq'end, hq'cost⟩ := ihm (r + 1) (by omega) q₁ hq₁v hq₁end
    rw [hqend] at hq₁cost
    have hsum_shift :
        exchArcCost I w₁ w₂ (wVert pStar r) (wVert pStar (r + 1)) +
          (∑ s ∈ Finset.range m,
            exchArcCost I w₁ w₂ (wVert pStar (r + 1 + s)) (wVert pStar (r + 1 + s + 1))) =
        ∑ s ∈ Finset.range (m + 1),
          exchArcCost I w₁ w₂ (wVert pStar (r + s)) (wVert pStar (r + s + 1)) := by
      rw [Finset.sum_range_succ', add_comm, Nat.add_zero]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by rw [show r + 1 + s = r + (s + 1) by omega]
    exact ⟨q', hq'v, hq'end, by linarith⟩

/-- Every optimal-swap-compatible `k`-element independent set has all weights `≥ m` where `m` is
the maximum weight on `extSet M I`. -/
private theorem sup_ext_le_mem_of_isCardWeightOpt {E : Type u} [Fintype E] [DecidableEq E]
    {M : Matroid E} {w : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt : IsCardWeightOpt M w k I) (hX_ne : (extSet M I).Nonempty) {x : E} (hx : x ∈ I) :
    (extSet M I).sup' hX_ne w ≤ w x :=
  Finset.sup'_le hX_ne w fun z hz => by
    rcases mem_extSet.mp hz with ⟨hzI, hz_ind⟩
    exact isCardWeightOpt_swap_le hOpt hx hzI
      (hz_ind.subset (Finset.coe_subset.mpr
        (Finset.insert_subset_insert z (Finset.erase_subset x I))))

/-- Along a minimum-cost, minimum-length augmenting walk `pStar`, no non-initial even vertex
`wVert pStar (idx + 1)` (preceded by `wVert pStar idx ∈ I`) can extend `I` in `M₁`. -/
private theorem frank_minAugWalk_no_intermediate_X₁ {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    (hX₁_ne : (extSet M₁ I).Nonempty) {m₂ : ℤ} {pStar : WalkCode E}
    (hMinWalk : IsMinAugWalk M₁ M₂ I w₁ w₂ ((extSet M₁ I).sup' hX₁_ne w₁) m₂ pStar)
    {idx : ℕ} (hidx_le : idx + 1 ≤ pStar.fst.val)
    (hxI : wVert pStar idx ∈ I) (hy_notI : wVert pStar (idx + 1) ∉ I) :
    ¬ M₁.Indep ((insert (wVert pStar (idx + 1)) I : Finset E) : Set E) := by
  let m₁ : ℤ := (extSet M₁ I).sup' hX₁_ne w₁
  intro hind
  let a0 : ℕ := idx + 1
  let sLen : ℕ := pStar.fst.val - a0
  let q : WalkCode E := ⟨⟨sLen, by omega⟩, fun r => wVert pStar (a0 + r.val)⟩
  have hwq : ∀ {r : ℕ}, r ≤ sLen → wVert q r = wVert pStar (a0 + r) := fun hr => wVert_lt q hr
  have hq_valid : isSimpleExchWalk M₁ M₂ I (extSet M₁ I) q :=
    ⟨fun u v huv => by
        have hu : u.val < sLen + 1 := u.isLt
        have hv : v.val < sLen + 1 := v.isLt
        have := isSimpleExchWalk_inj hMinWalk.valid (a := a0 + u.val) (b := a0 + v.val)
          (by omega) (by omega) huv
        exact Fin.ext (by omega),
      by rw [hwq (Nat.zero_le _), Nat.add_zero]; exact mem_extSet.mpr ⟨hy_notI, hind⟩,
      fun r hr => by
        have hr_lt : r < sLen := Finset.mem_range.mp hr
        rw [hwq (Nat.le_of_lt hr_lt), hwq (by omega), show a0 + (r + 1) = a0 + r + 1 by omega]
        exact hMinWalk.valid.right.right (a0 + r) (Finset.mem_range.mpr (by omega))⟩
  have hq_end : walkEnd q = walkEnd pStar := by
    change wVert q sLen = wVert pStar pStar.fst.val
    rw [hwq (le_refl _), show a0 + sLen = pStar.fst.val by omega]
  obtain ⟨_, _, hp_split, _⟩ :=
    walkPrefix_valid_and_cost (m₁ := m₁) hOpt₁ hOpt₂ hMinWalk.valid hidx_le
  have hpref_ge : m₁ - w₁ (wVert pStar a0) ≤
      exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar a0 hidx_le) := by
    have hpre_nn := exchWalkCost_nonneg hOpt₁ hOpt₂ hX₁_ne
      (walkPrefix_valid_and_cost (m₁ := m₁) hOpt₁ hOpt₂ hMinWalk.valid (j := idx) (by omega)).1
    have hstep := exchWalkCost_walkPrefix_succ I w₁ w₂ m₁ pStar (r := idx) hidx_le
    rw [exchArcCost_of_mem hxI] at hstep
    have hxi_m₁ : m₁ ≤ w₁ (wVert pStar idx) := sup_ext_le_mem_of_isCardWeightOpt hOpt₁ hX₁_ne hxI
    linarith
  have hq_cost_eq : exchWalkCost I w₁ w₂ m₁ q = (m₁ - w₁ (wVert pStar a0)) +
      ∑ t ∈ Finset.range sLen,
        exchArcCost I w₁ w₂ (wVert pStar (a0 + t)) (wVert pStar (a0 + t + 1)) := by
    unfold exchWalkCost
    rw [hwq (Nat.zero_le _), Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < sLen := Finset.mem_range.mp hr
    rw [hwq (Nat.le_of_lt hr_lt), hwq (by omega), show a0 + (r + 1) = a0 + r + 1 by omega]
  have hq_X₂ : walkEnd q ∈ extSet M₂ I := hq_end.symm ▸ hMinWalk.end_mem
  have hq_aug_le : augWalkCost I w₁ w₂ m₁ m₂ q ≤ augWalkCost I w₁ w₂ m₁ m₂ pStar := by
    unfold augWalkCost
    rw [hq_end, hq_cost_eq]
    linarith
  have hlen_ge := hMinWalk.min_len q hq_valid hq_X₂
    (le_antisymm hq_aug_le (hMinWalk.min_cost q hq_valid hq_X₂))
  change pStar.fst.val ≤ sLen at hlen_ge
  omega

/-- Along a minimum-cost, minimum-length augmenting walk `pStar`, no non-terminal even vertex
`wVert pStar j0` (followed by `wVert pStar (j0 + 1) ∈ I`) can extend `I` in `M₂`. -/
private theorem frank_minAugWalk_no_intermediate_X₂ {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    (hX₂_ne : (extSet M₂ I).Nonempty) {m₁ : ℤ} {pStar : WalkCode E}
    (hMinWalk : IsMinAugWalk M₁ M₂ I w₁ w₂ m₁ ((extSet M₂ I).sup' hX₂_ne w₂) pStar)
    {j0 : ℕ} (hj0_lt : j0 < pStar.fst.val)
    (hy_notI : wVert pStar j0 ∉ I) (hxI : wVert pStar (j0 + 1) ∈ I) :
    ¬ M₂.Indep ((insert (wVert pStar j0) I : Finset E) : Set E) := by
  let m₂ : ℤ := (extSet M₂ I).sup' hX₂_ne w₂
  intro hind
  have hj0_le : j0 ≤ pStar.fst.val := Nat.le_of_lt hj0_lt
  obtain ⟨hq_valid, hq_end, hq_split, _⟩ :=
    walkPrefix_valid_and_cost (m₁ := m₁) hOpt₁ hOpt₂ hMinWalk.valid hj0_le
  have hfirst_le : exchArcCost I w₁ w₂ (wVert pStar j0) (wVert pStar (j0 + 1)) ≤
      ∑ s ∈ Finset.range (pStar.fst.val - j0),
        exchArcCost I w₁ w₂ (wVert pStar (j0 + s)) (wVert pStar (j0 + s + 1)) := by
    simpa only [Nat.add_zero] using Finset.single_le_sum
      (f := fun s => exchArcCost I w₁ w₂ (wVert pStar (j0 + s)) (wVert pStar (j0 + s + 1)))
      (fun s hs => exchArcCost_nonneg hOpt₁ hOpt₂
        (hMinWalk.valid.right.right (j0 + s)
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))))
      (Finset.mem_range.mpr (by omega : 0 < pStar.fst.val - j0))
  rw [exchArcCost_of_notMem hy_notI] at hfirst_le
  have hxi_m₂ : m₂ ≤ w₂ (wVert pStar (j0 + 1)) :=
    sup_ext_le_mem_of_isCardWeightOpt hOpt₂ hX₂_ne hxI
  have hend_m₂ : w₂ (walkEnd pStar) ≤ m₂ := Finset.le_sup' w₂ hMinWalk.end_mem
  have hq_X₂ : walkEnd (walkPrefix pStar j0 hj0_le) ∈ extSet M₂ I :=
    hq_end.symm ▸ mem_extSet.mpr ⟨hy_notI, hind⟩
  have hq_aug_le : augWalkCost I w₁ w₂ m₁ m₂ (walkPrefix pStar j0 hj0_le) ≤
      augWalkCost I w₁ w₂ m₁ m₂ pStar := by
    unfold augWalkCost
    rw [hq_end]
    linarith
  have hlen_ge := hMinWalk.min_len (walkPrefix pStar j0 hj0_le) hq_valid hq_X₂
    (le_antisymm hq_aug_le (hMinWalk.min_cost _ hq_valid hq_X₂))
  change pStar.fst.val ≤ j0 at hlen_ge
  omega

/-- Vertices along a simple exchange walk alternate between `Iᶜ` (even indices) and `I` (odd
indices). -/
private theorem isSimpleExchWalk_parity {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : Matroid E} {I : Finset E} {pStar : WalkCode E}
    (hpStar_val : isSimpleExchWalk M₁ M₂ I (extSet M₁ I) pStar) :
    ∀ r : ℕ, r ≤ pStar.fst.val → (wVert pStar r ∈ I ↔ r % 2 = 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [(mem_extSet.mp hpStar_val.right.left).left, Nat.zero_mod, zero_ne_one]
  | succ r ihr =>
    intro hr
    have prev := ihr (by omega)
    rcases hpStar_val.right.right r (Finset.mem_range.mpr (by omega)) with
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · have := prev.mp h1; simp only [h2, false_iff]; omega
    · have : r % 2 ≠ 1 := fun h => h1 (prev.mpr h); simp only [h2, true_iff]; omega

/-- Given dual potentials `delta` satisfying the swap and source/sink inequalities and matching
prefix walk costs along a minimum-cost, minimum-length augmenting walk `pStar`, augmenting `I`
along `pStar` produces a `(k + 1)`-weight-optimal common independent set for `(w₁ + delta,
w₂ - delta)`. -/
private theorem frank_augment_along_minWalk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : Matroid E) {w₁ w₂ delta : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    (hX₁_ne : (extSet M₁ I).Nonempty) (hX₂_ne : (extSet M₂ I).Nonempty)
    {pStar : WalkCode E}
    (hMinWalk : IsMinAugWalk M₁ M₂ I w₁ w₂
      ((extSet M₁ I).sup' hX₁_ne w₁) ((extSet M₂ I).sup' hX₂_ne w₂) pStar)
    (hw₁'_swap : ∀ x ∈ I, ∀ y ∉ I, M₁.Indep ((insert y (I.erase x) : Finset E) : Set E) →
      w₁ y + delta y ≤ w₁ x + delta x)
    (hw₂'_swap : ∀ x ∈ I, ∀ y ∉ I, M₂.Indep ((insert y (I.erase x) : Finset E) : Set E) →
      w₂ y - delta y ≤ w₂ x - delta x)
    (hw₁'_X₁ : ∀ y ∉ I, M₁.Indep ((insert y I : Finset E) : Set E) →
      w₁ y + delta y ≤ (extSet M₁ I).sup' hX₁_ne w₁)
    (hw₂'_X₂ : ∀ y ∉ I, M₂.Indep ((insert y I : Finset E) : Set E) →
      w₂ y - delta y ≤ (extSet M₂ I).sup' hX₂_ne w₂ -
        augWalkCost I w₁ w₂ ((extSet M₁ I).sup' hX₁_ne w₁) ((extSet M₂ I).sup' hX₂_ne w₂) pStar)
    (hpref_delta : ∀ {j : ℕ} (hj : j ≤ pStar.fst.val),
      delta (wVert pStar j) =
        exchWalkCost I w₁ w₂ ((extSet M₁ I).sup' hX₁_ne w₁) (walkPrefix pStar j hj)) :
    ∃ I' : Finset E,
      IsCardWeightOpt M₁ (fun v => w₁ v + delta v) (k + 1) I' ∧
      IsCardWeightOpt M₂ (fun v => w₂ v - delta v) (k + 1) I' := by
  let m₁ : ℤ := (extSet M₁ I).sup' hX₁_ne w₁
  let m₂ : ℤ := (extSet M₂ I).sup' hX₂_ne w₂
  let D : ℤ := augWalkCost I w₁ w₂ m₁ m₂ pStar
  let w₁' (v : E) : ℤ := w₁ v + delta v
  let w₂' (v : E) : ℤ := w₂ v - delta v
  have hpref_step : ∀ {r : ℕ} (hr : r < pStar.fst.val),
      delta (wVert pStar (r + 1)) - delta (wVert pStar r) =
        exchArcCost I w₁ w₂ (wVert pStar r) (wVert pStar (r + 1)) := fun hr => by
    rw [hpref_delta hr, hpref_delta (Nat.le_of_lt hr),
      exchWalkCost_walkPrefix_succ I w₁ w₂ m₁ pStar hr]
    ring
  have hparity := isSimpleExchWalk_parity hMinWalk.valid
  have hlen_even : pStar.fst.val % 2 = 0 := by
    have hp := hparity pStar.fst.val (le_refl _)
    have : pStar.fst.val % 2 ≠ 1 := fun h1 => (mem_extSet.mp hMinWalk.end_mem).1 (hp.mpr h1)
    omega
  let t : ℕ := pStar.fst.val / 2
  have hlen_eq : pStar.fst.val = 2 * t :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlen_even)).symm
  let ySeq (i : Fin (t + 1)) : E := wVert pStar (2 * i.val)
  let xSeq (i : Fin t) : E := wVert pStar (2 * i.val + 1)
  have hlin_inj : ∀ {n c : ℕ}, (∀ i : Fin n, 2 * i.val + c ≤ pStar.fst.val) →
      Function.Injective (fun i : Fin n => wVert pStar (2 * i.val + c)) := fun hle _ _ h =>
    Fin.ext (Nat.mul_left_cancel two_pos
      (Nat.add_right_cancel (isSimpleExchWalk_inj hMinWalk.valid (hle _) (hle _) h)))
  have hySeq_inj : Function.Injective ySeq := hlin_inj (c := 0) fun i => by omega
  have hxSeq_inj : Function.Injective xSeq := hlin_inj (c := 1) fun i => by omega
  have hySeq_notI : ∀ i : Fin (t + 1), ySeq i ∉ I := fun i hi =>
    absurd ((hparity (2 * i.val) (by omega)).mp hi) (by omega)
  have hxSeq_I : ∀ i : Fin t, xSeq i ∈ I := fun i =>
    (hparity (2 * i.val + 1) (by omega)).mpr (by omega)
  have harc_M₂ : ∀ i : Fin t,
      M₂.Indep ((insert (ySeq i.castSucc) (I.erase (xSeq i)) : Finset E) : Set E) := fun i =>
    (hMinWalk.valid.right.right (2 * i.val) (Finset.mem_range.mpr (by omega))).elim
      (fun h => absurd h.1 (hySeq_notI i.castSucc)) (fun h => h.2.2)
  have harc_M₁ : ∀ i : Fin t,
      M₁.Indep ((insert (ySeq i.succ) (I.erase (xSeq i)) : Finset E) : Set E) := fun i =>
    (hMinWalk.valid.right.right (2 * i.val + 1) (Finset.mem_range.mpr (by omega))).elim
      (fun h => h.2.2) (fun h => absurd (hxSeq_I i) h.1)
  have hw₁'_tight : ∀ i : Fin t, w₁' (xSeq i) = w₁' (ySeq i.succ) := fun i => by
    have hs := hpref_step (r := 2 * i.val + 1) (by omega)
    have h2i : 2 * i.val + 1 + 1 = 2 * i.succ.val := by
      rw [Fin.val_succ]
      ring
    rw [h2i, exchArcCost_of_mem (hxSeq_I i)] at hs
    dsimp only [w₁', xSeq, ySeq] at hs ⊢
    linarith
  have hw₂'_tight : ∀ i : Fin t, w₂' (xSeq i) = w₂' (ySeq i.castSucc) := fun i => by
    have hs := hpref_step (r := 2 * i.val) (by omega)
    change delta (xSeq i) - delta (ySeq i.castSucc) =
      exchArcCost I w₁ w₂ (ySeq i.castSucc) (xSeq i) at hs
    rw [exchArcCost_of_notMem (hySeq_notI i.castSucc)] at hs
    dsimp only [w₂'] at ⊢
    linarith
  have hyt : ySeq (Fin.last t) = walkEnd pStar := congrArg (wVert pStar) hlen_eq.symm
  have hw₁'_y0 : w₁' (ySeq 0) = m₁ := by
    have hd0 := hpref_delta (Nat.zero_le pStar.fst.val)
    rw [exchWalkCost_walkPrefix_zero] at hd0
    change w₁ (wVert pStar 0) + delta (wVert pStar 0) = m₁
    linarith
  have hw₂'_yt : w₂' (ySeq (Fin.last t)) = m₂ - D := by
    have hdlast : delta (walkEnd pStar) = exchWalkCost I w₁ w₂ m₁ pStar :=
      hpref_delta (le_refl pStar.fst.val)
    change w₂ (ySeq (Fin.last t)) - delta (ySeq (Fin.last t)) = m₂ - D
    rw [hyt]
    dsimp only [D, augWalkCost]
    linarith
  have hno_zero_shortcut : ∀ {a b : ℕ}, a + 1 < b → b ≤ pStar.fst.val →
      exchArc M₁ M₂ I (wVert pStar a) (wVert pStar b) →
      delta (wVert pStar a) + exchArcCost I w₁ w₂ (wVert pStar a) (wVert pStar b) ≠
        delta (wVert pStar b) := by
    intro a b hab hb_le harc_ab heq_ab
    obtain ⟨q, hq_valid, hq_end, hq_cost, hq_lt⟩ :=
      exists_shortcut_simpleExchWalk (m₁ := m₁) hMinWalk.valid hab hb_le harc_ab hpref_step heq_ab
    have hlen_ge := hMinWalk.min_len q hq_valid (hq_end.symm ▸ hMinWalk.end_mem) (by
      simp only [augWalkCost, hq_end]
      exact congrArg (· + _) hq_cost)
    omega
  refine ⟨(I \ Finset.univ.image xSeq) ∪ Finset.univ.image ySeq, ?_, ?_⟩
  · exact isCardWeightOpt_succ_of_swap_partition M₁ w₁' m₁ hOpt₁.left hOpt₁.right.left
      hw₁'_swap hw₁'_X₁ hxSeq_inj hySeq_inj hxSeq_I hySeq_notI
      (i₀ := 0) (emb := Fin.succ) (fun i => (i.val : ℤ))
      (fun _ _ h => Fin.ext (Int.ofNat.inj h)) (Fin.succ_injective t) Fin.succ_ne_zero
      (fun j => Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j) harc_M₁
      (fun i j hw_eq hij hind =>
        hno_zero_shortcut (a := 2 * i.val + 1) (b := 2 * j.val + 2)
          (by omega) (by omega) (Or.inl ⟨hxSeq_I i, hySeq_notI j.succ, hind⟩)
          (by
            change delta (xSeq i) + exchArcCost I w₁ w₂ (xSeq i) (ySeq j.succ) = delta (ySeq j.succ)
            rw [exchArcCost_of_mem (hxSeq_I i)]
            have h2 := hw_eq.trans (hw₁'_tight j)
            dsimp only [w₁'] at h2
            linarith))
      (fun i => frank_minAugWalk_no_intermediate_X₁ hOpt₁ hOpt₂ hX₁_ne hMinWalk
        (idx := 2 * i.val + 1) (by omega) (hxSeq_I i) (hySeq_notI i.succ))
      (mem_extSet.mp hMinWalk.valid.right.left).right hw₁'_tight hw₁'_y0
  · exact isCardWeightOpt_succ_of_swap_partition M₂ w₂' (m₂ - D) hOpt₂.left hOpt₁.right.left
      hw₂'_swap hw₂'_X₂ hxSeq_inj hySeq_inj hxSeq_I hySeq_notI
      (i₀ := Fin.last t) (emb := Fin.castSucc) (fun i => -(i.val : ℤ))
      (fun _ _ h => Fin.ext (Int.ofNat.inj (neg_inj.mp h))) (Fin.castSucc_injective t)
      Fin.castSucc_ne_last (fun j => Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j)
      harc_M₂
      (fun i j hw_eq hij hind =>
        hno_zero_shortcut (a := 2 * j.val) (b := 2 * i.val + 1)
          (by omega) (by omega) (Or.inr ⟨hySeq_notI j.castSucc, hxSeq_I i, hind⟩)
          (by
            change delta (ySeq j.castSucc) + exchArcCost I w₁ w₂ (ySeq j.castSucc) (xSeq i) =
              delta (xSeq i)
            rw [exchArcCost_of_notMem (hySeq_notI j.castSucc)]
            have h2 := hw_eq.trans (hw₂'_tight j)
            dsimp only [w₂'] at h2
            linarith))
      (fun i => frank_minAugWalk_no_intermediate_X₂ hOpt₁ hOpt₂ hX₂_ne hMinWalk
        (j0 := 2 * i.val) (by omega) (hySeq_notI i.castSucc) (hxSeq_I i))
      (hyt.symm ▸ (mem_extSet.mp hMinWalk.end_mem).right) hw₂'_tight hw₂'_yt

/-- Unified primal–dual single-augmentation or exact separator step: given `k`-weight-optimal
`(I, w₁, w₂)`, either there exists `R : Finset E` certifying
`(I.card : ℕ∞) = M₁.eRk ↑(Finset.univ \ R) + M₂.eRk ↑R`, or there exists a
`(k + 1)`-weight-optimal `(I', w₁', w₂')` with `w₁' + w₂' = w₁ + w₂`. -/
private theorem frank_augment_or_separator {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : Matroid E) {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I) :
    (∃ R : Finset E,
      (I.card : ℕ∞) = M₁.eRk ((Finset.univ \ R : Finset E) : Set E) + M₂.eRk (R : Set E)) ∨
      ∃ (I' : Finset E) (w₁' w₂' : E → ℤ),
        (∀ e : E, w₁' e + w₂' e = w₁ e + w₂ e) ∧
        IsCardWeightOpt M₁ w₁' (k + 1) I' ∧
        IsCardWeightOpt M₂ w₂' (k + 1) I' := by
  let X₁ := extSet M₁ I
  let X₂ := extSet M₂ I
  let _ : DecidablePred (isSimpleExchWalk M₁ M₂ I X₁) := Classical.decPred _
  let walksTo (v : E) : Finset (WalkCode E) :=
    Finset.univ.filter fun p => isSimpleExchWalk M₁ M₂ I X₁ p ∧ walkEnd p = v
  let U : Finset E := Finset.univ.filter fun v => (walksTo v).Nonempty
  have hmem_U : ∀ {p : WalkCode E}, isSimpleExchWalk M₁ M₂ I X₁ p → walkEnd p ∈ U :=
    fun {p} hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, rfl⟩⟩⟩
  have hX₁_sub_U : X₁ ⊆ U := fun _ hy => by
    obtain ⟨_, hp₀, hp₀_end, _⟩ := exists_zero_simpleExchWalk
      (M₁ := M₁) (M₂ := M₂) (I := I) (w₁ := w₁) (w₂ := w₂) (m₁ := 0) hy
    exact hp₀_end ▸ hmem_U hp₀
  have hU_closed : ∀ {u v : E}, u ∈ U → exchArc M₁ M₂ I u v → v ∈ U := fun hu harc => by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp_val, rfl⟩
    obtain ⟨_, hq_val, hq_end, _⟩ := extend_simpleExchWalk (m₁ := 0) hOpt₁ hOpt₂ hp_val harc
    exact hq_end ▸ hmem_U hq_val
  by_cases hUX₂_ne : (U ∩ X₂).Nonempty
  · right
    obtain ⟨y₀, hy₀⟩ := hUX₂_ne
    obtain ⟨pInit, hpInit⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₀).1).2
    rcases (Finset.mem_filter.mp hpInit).2 with ⟨hpInit_val, hpInit_end⟩
    have hX₁_ne : X₁.Nonempty := ⟨wVert pInit 0, hpInit_val.2.1⟩
    have hX₂_ne : X₂.Nonempty := ⟨y₀, (Finset.mem_inter.mp hy₀).2⟩
    let m₁ : ℤ := X₁.sup' hX₁_ne w₁
    let m₂ : ℤ := X₂.sup' hX₂_ne w₂
    let dU (v : E) (hv : v ∈ U) : ℤ :=
      (walksTo v).inf' (Finset.mem_filter.mp hv).right (exchWalkCost I w₁ w₂ m₁)
    have hdU_le : ∀ {v : E} (hv : v ∈ U) {p : WalkCode E},
        isSimpleExchWalk M₁ M₂ I X₁ p → walkEnd p = v →
        dU v hv ≤ exchWalkCost I w₁ w₂ m₁ p := fun {v} _ {p} hp hend =>
      Finset.inf'_le (exchWalkCost I w₁ w₂ m₁)
        (show p ∈ walksTo v from Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, hend⟩)
    have hdU_attained : ∀ {v : E} (hv : v ∈ U), ∃ p : WalkCode E,
        isSimpleExchWalk M₁ M₂ I X₁ p ∧ walkEnd p = v ∧
          exchWalkCost I w₁ w₂ m₁ p = dU v hv := fun {v} hv => by
      obtain ⟨p, hp, hpeq⟩ := (walksTo v).exists_mem_eq_inf' (Finset.mem_filter.mp hv).2
        (exchWalkCost I w₁ w₂ m₁)
      exact ⟨p, (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, hpeq.symm⟩
    let augWalks : Finset (WalkCode E) :=
      Finset.univ.filter fun p => isSimpleExchWalk M₁ M₂ I X₁ p ∧ walkEnd p ∈ X₂
    have hAug_ne : augWalks.Nonempty := ⟨pInit, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpInit_val, hpInit_end.symm ▸ (Finset.mem_inter.mp hy₀).2⟩⟩
    obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := augWalks.exists_min_image
      (fun p => toLex (augWalkCost I w₁ w₂ m₁ m₂ p, p.fst.val)) hAug_ne
    have hMinWalk : IsMinAugWalk M₁ M₂ I w₁ w₂ m₁ m₂ pStar :=
      ⟨(Finset.mem_filter.mp hpStar_mem).2.1, (Finset.mem_filter.mp hpStar_mem).2.2,
        fun q hqv hqX₂ => by
          rcases Prod.Lex.toLex_le_toLex.mp
              (hpStar_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqv, hqX₂⟩)) with
            hlt | ⟨heq, _⟩ <;> omega,
        fun q hqv hqX₂ hqeq => by
          rcases Prod.Lex.toLex_le_toLex.mp
              (hpStar_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqv, hqX₂⟩)) with
            hlt | ⟨_, hle⟩ <;> omega⟩
    let D : ℤ := augWalkCost I w₁ w₂ m₁ m₂ pStar
    have hdU_tri : ∀ {u v : E} (hu : u ∈ U) (harc : exchArc M₁ M₂ I u v),
        dU v (hU_closed hu harc) ≤ dU u hu + exchArcCost I w₁ w₂ u v := fun hu harc => by
      obtain ⟨p, hpv, hpend, hpeq⟩ := hdU_attained hu
      obtain ⟨q, hqv, hqend, hqcost⟩ :=
        extend_simpleExchWalk hOpt₁ hOpt₂ hpv (hpend.symm ▸ harc)
      have hinf := hdU_le (hU_closed hu harc) hqv hqend
      rw [hpend] at hqcost
      linarith
    let delta (v : E) : ℤ := if hv : v ∈ U then min (dU v hv) D else D
    have hdelta_le_D : ∀ v : E, delta v ≤ D := fun v => by
      by_cases hv : v ∈ U <;> simp [delta, hv]
    have hdelta_tri : ∀ {u v : E}, exchArc M₁ M₂ I u v →
        delta v ≤ delta u + exchArcCost I w₁ w₂ u v := fun {u v} harc => by
      have hnn := exchArcCost_nonneg hOpt₁ hOpt₂ harc
      by_cases hu : u ∈ U
      · have hv := hU_closed hu harc
        simp only [delta, hu, hv, ↓reduceDIte]
        rcases min_choice (dU u hu) D with h | h <;> rw [h]
        · exact (min_le_left _ _).trans (hdU_tri hu harc)
        · exact (min_le_right _ _).trans (by linarith)
      · simp only [delta, hu, ↓reduceDIte]
        exact (hdelta_le_D v).trans (by linarith)
    have hw₁'_X₁ : ∀ y ∉ I, M₁.Indep ((insert y I : Finset E) : Set E) →
        w₁ y + delta y ≤ m₁ := fun y hy hind => by
      have hyX₁ : y ∈ X₁ := mem_extSet.mpr ⟨hy, hind⟩
      have hyU : y ∈ U := hX₁_sub_U hyX₁
      obtain ⟨p₀, hp₀_val, hp₀_end, hp₀_cost⟩ := exists_zero_simpleExchWalk
        (M₁ := M₁) (M₂ := M₂) (I := I) (w₁ := w₁) (w₂ := w₂) (m₁ := m₁) hyX₁
      have hd_le := hp₀_cost ▸ hdU_le hyU hp₀_val hp₀_end
      have hdel : delta y ≤ dU y hyU := by simp only [delta, hyU, ↓reduceDIte, min_le_left]
      linarith
    have hw₂'_X₂ : ∀ y ∉ I, M₂.Indep ((insert y I : Finset E) : Set E) →
        w₂ y - delta y ≤ m₂ - D := fun y hy hind => by
      have hyX₂ : y ∈ X₂ := mem_extSet.mpr ⟨hy, hind⟩
      have hm₂_le : w₂ y ≤ m₂ := Finset.le_sup' w₂ hyX₂
      by_cases hyU : y ∈ U
      · obtain ⟨p, hpv, hpend, hpeq⟩ := hdU_attained hyU
        have h1 : D ≤ exchWalkCost I w₁ w₂ m₁ p + (m₂ - w₂ y) := by
          simpa only [D, augWalkCost, hpend] using hMinWalk.min_cost p hpv (hpend.symm ▸ hyX₂)
        have hdel : D - (m₂ - w₂ y) ≤ delta y := by
          simp only [delta, hyU, ↓reduceDIte]
          exact le_min (by linarith) (by linarith)
        linarith
      · simp only [delta, hyU, ↓reduceDIte]
        linarith
    have hpref_delta : ∀ {j : ℕ} (hj : j ≤ pStar.fst.val),
        delta (wVert pStar j) = exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j hj) := fun hj => by
      obtain ⟨hpj_val, hpj_end, hpj_split, hpj_le⟩ :=
        walkPrefix_valid_and_cost (m₁ := m₁) hOpt₁ hOpt₂ hMinWalk.valid hj
      have hjU : wVert pStar _ ∈ U := hpj_end ▸ hmem_U hpj_val
      have hd_upper := hdU_le hjU hpj_val hpj_end
      obtain ⟨q₀, hq₀v, hq₀end, hq₀eq⟩ := hdU_attained hjU
      obtain ⟨q', hq'v, hq'end, hq'cost⟩ :=
        exchWalk_suffix_extend (m₁ := m₁) hOpt₁ hOpt₂ hMinWalk.valid
          (pStar.fst.val - _) _ (Nat.add_sub_of_le hj) q₀ hq₀v hq₀end
      have hD_le_q' : exchWalkCost I w₁ w₂ m₁ pStar + (m₂ - w₂ (walkEnd pStar)) ≤
          exchWalkCost I w₁ w₂ m₁ q' + (m₂ - w₂ (walkEnd pStar)) := by
        simpa only [augWalkCost, hq'end] using
          hMinWalk.min_cost q' hq'v (hq'end.symm ▸ hMinWalk.end_mem)
      have hd_eq : dU _ hjU = exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar _ hj) := by linarith
      have hle_D : exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar _ hj) ≤ D := by
        have := Finset.le_sup' w₂ hMinWalk.end_mem
        dsimp only [D, augWalkCost]
        linarith
      simp only [delta, hjU, ↓reduceDIte, hd_eq, min_eq_left hle_D]
    obtain ⟨I', hOpt₁', hOpt₂'⟩ := frank_augment_along_minWalk M₁ M₂ hOpt₁ hOpt₂ hX₁_ne hX₂_ne
      hMinWalk
      (fun x hx y hy hind => by
        linarith [exchArcCost_of_mem (w₁ := w₁) (w₂ := w₂) (v := y) hx,
          hdelta_tri (Or.inl ⟨hx, hy, hind⟩)])
      (fun x hx y hy hind => by
        linarith [exchArcCost_of_notMem (w₁ := w₁) (w₂ := w₂) (v := x) hy,
          hdelta_tri (Or.inr ⟨hy, hx, hind⟩)])
      hw₁'_X₁ hw₂'_X₂ hpref_delta
    exact ⟨I', fun v => w₁ v + delta v, fun v => w₂ v - delta v,
      fun _ => by ring, hOpt₁', hOpt₂'⟩
  · exact Or.inl ⟨U, card_eq_eRk_add_eRk_of_closed (Finset.subset_univ I) ⟨hOpt₁.1, hOpt₂.1⟩
      (fun y hy hind => hX₁_sub_U (mem_extSet.mpr ⟨(Finset.mem_sdiff.mp hy).2, hind⟩))
      (fun y hy hind => hUX₂_ne ⟨y, Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hy).1, mem_extSet.mpr ⟨(Finset.mem_sdiff.mp hy).2, hind⟩⟩⟩)
      (fun x hx y hy hind => hU_closed (Finset.mem_inter.mp hx).1
        (Or.inl ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_sdiff.mp hy).2, hind⟩))
      (fun y hy x hx hind => hU_closed (Finset.mem_sdiff.mp hy).1
        (Or.inr ⟨(Finset.mem_sdiff.mp hy).2, hx, hind⟩))⟩

private theorem frank_card_weighted_matroid_intersection_finite {E : Type u} [Finite E]
    (M₁ M₂ : Matroid E) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep (I₀ : Set E) ∧ M₂.Indep (I₀ : Set E) ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsCardWeightOpt M₁ w₁ k I ∧
      IsCardWeightOpt M₂ w₂ k I := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.typeDecidableEq E
  induction k with
  | zero =>
    refine ⟨∅, w, fun _ => 0, fun e => add_zero (w e),
      ⟨(Finset.coe_empty (α := E)).symm ▸ M₁.empty_indep, rfl,
        fun J _ hJ => by rw [Finset.card_eq_zero.mp hJ]⟩,
      ⟨(Finset.coe_empty (α := E)).symm ▸ M₂.empty_indep, rfl,
        fun J _ hJ => by rw [Finset.card_eq_zero.mp hJ]⟩⟩
  | succ k ih =>
    obtain ⟨I₀, hI₀1, hI₀2, hI₀_card⟩ := hk
    obtain ⟨e₀, he₀⟩ : I₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨I, w₁, w₂, hw_sum, hOpt₁, hOpt₂⟩ := ih
      ⟨I₀.erase e₀, hI₀1.subset (Finset.coe_subset.mpr (Finset.erase_subset e₀ I₀)),
        hI₀2.subset (Finset.coe_subset.mpr (Finset.erase_subset e₀ I₀)), by
          rw [Finset.card_erase_of_mem he₀]
          omega⟩
    rcases frank_augment_or_separator M₁ M₂ hOpt₁ hOpt₂ with ⟨R, hsep⟩ |
        ⟨I', w₁', w₂', hw'_sum, hOpt₁', hOpt₂'⟩
    · exfalso
      have hle := IsCommonIndep.card_le_eRk_add_eRk (M₁ := M₁) (M₂ := M₂) ⟨hI₀1, hI₀2⟩
        (Finset.subset_univ I₀) (Finset.univ \ R)
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ R), ← hsep, Nat.cast_le] at hle
      have hIc := hOpt₁.right.left
      omega
    · exact ⟨I', w₁', w₂', fun e => (hw'_sum e).trans (hw_sum e), hOpt₁', hOpt₂'⟩

private theorem comap_subtype_indep_iff {E : Type u} (M : Matroid E) {S : Finset E}
    (K : Finset S) :
    (M.comap (Subtype.val : S → E)).Indep (K : Set S) ↔
      M.Indep ((K.map (Function.Embedding.subtype (· ∈ S)) : Finset E) : Set E) := by
  rw [Matroid.comap_indep_iff, and_iff_left Subtype.val_injective.injOn, Finset.coe_map]
  rfl

/-- **Frank's Fixed-Cardinality Pure-`ℤ` Weighted Matroid Intersection Theorem** ([Frank1981];
[Edmonds1970]; [Schrijver2003]): for matroids `M₁, M₂ : Matroid E` with finite common ground set
`(M₁.E ∩ M₂.E).Finite` (allowing `M₁.E` and `M₂.E` individually to be infinite) admitting a common
independent set of size `k`, and every integer weight function `w : E → ℤ`, there exist a common
`k`-element independent set `I` and an exact integer weight splitting `w = w₁ + w₂` such that `I`
simultaneously maximizes `w₁` over `k`-element independent sets of `M₁` and `w₂` over `k`-element
independent sets of `M₂`. -/
theorem frank_card_weighted_matroid_intersection {E : Type u}
    (M₁ M₂ : Matroid E) (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep (I₀ : Set E) ∧ M₂.Indep (I₀ : Set E) ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsCardWeightOpt M₁ w₁ k I ∧
      IsCardWeightOpt M₂ w₂ k I := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let _ : DecidablePred (· ∈ M₁.E) := Classical.decPred _
  let S : Finset E := hfin.toFinset
  let emb : S ↪ E := Function.Embedding.subtype (· ∈ S)
  obtain ⟨I₀, hI₀1, hI₀2, hI₀c⟩ := hk
  have hI₀_map : (I₀.subtype (· ∈ S)).map emb = I₀ :=
    Finset.subtype_map_of_mem fun e he =>
      hfin.mem_toFinset.mpr ⟨hI₀1.subset_ground he, hI₀2.subset_ground he⟩
  obtain ⟨I, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection_finite
      (M₁.comap (Subtype.val : S → E)) (M₂.comap (Subtype.val : S → E)) (w ∘ Subtype.val)
      ⟨I₀.subtype (· ∈ S), (comap_subtype_indep_iff M₁ _).mpr (hI₀_map.symm ▸ hI₀1),
        (comap_subtype_indep_iff M₂ _).mpr (hI₀_map.symm ▸ hI₀2), by
          rw [← Finset.card_map emb, hI₀_map, hI₀c]⟩
  have hpush : ∀ {M : Matroid E} {u : S → ℤ} {w' : E → ℤ},
      (∀ s : S, w' s.val = u s) →
      (∀ e ∈ M.E, e ∉ S → w' e = -2 * ∑ s : S, |u s|) →
      IsCardWeightOpt (M.comap Subtype.val) u k I →
      IsCardWeightOpt M w' k (I.map emb) := by
    intro M u w' hw_in hw_out hOpt
    refine ⟨(comap_subtype_indep_iff M I).mp hOpt.1, (Finset.card_map emb).trans hOpt.2.1,
      fun J hJ hJc => ?_⟩
    have hsum_I : ∑ e ∈ I.map emb, w' e = ∑ s ∈ I, u s :=
      Finset.sum_subtype_map_embedding fun s _ => hw_in s
    by_cases hne : (J.filter (· ∉ S)).Nonempty
    · let B : ℤ := ∑ s : S, |u s|
      have habs : ∀ T : Finset S, |∑ s ∈ T, u s| ≤ B := fun T =>
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
      rw [← Finset.sum_filter_add_sum_filter_not J (· ∈ S), ← Finset.subtype_map (· ∈ S),
        Finset.sum_subtype_map_embedding fun s _ => hw_in s,
        Finset.sum_congr rfl fun e he =>
          hw_out e (hJ.subset_ground (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2,
        Finset.sum_const, nsmul_eq_mul, hsum_I]
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset S)) fun s _ => abs_nonneg (u s),
        show (1 : ℤ) ≤ (J.filter (· ∉ S)).card from Int.ofNat_le.mpr (Finset.card_pos.mpr hne),
        (abs_le.mp (habs (J.subtype (· ∈ S)))).2, (abs_le.mp (habs I)).1]
    · have hJ_map : (J.subtype (· ∈ S)).map emb = J :=
        Finset.subtype_map_of_mem fun e he =>
          by_contra fun hnot => hne ⟨e, Finset.mem_filter.mpr ⟨he, hnot⟩⟩
      rw [← hJ_map, Finset.sum_subtype_map_embedding fun s _ => hw_in s, hsum_I]
      exact hOpt.2.2 (J.subtype (· ∈ S)) ((comap_subtype_indep_iff M _).mpr (hJ_map.symm ▸ hJ))
        (by rw [← Finset.card_map emb, hJ_map, hJc])
  let B₁ : ℤ := ∑ s : S, |u₁ s|
  let B₂ : ℤ := ∑ s : S, |u₂ s|
  let w₁ : E → ℤ := fun e =>
    if h : e ∈ S then u₁ ⟨e, h⟩ else if e ∈ M₁.E then -2 * B₁ else w e + 2 * B₂
  let w₂ : E → ℤ := fun e =>
    if h : e ∈ S then u₂ ⟨e, h⟩ else if e ∈ M₁.E then w e + 2 * B₁ else -2 * B₂
  refine ⟨I.map emb, w₁, w₂, fun e => ?_,
    hpush (fun s => by simp only [w₁, s.property, ↓reduceDIte])
      (fun e he₁ heS => by simp only [w₁, heS, ↓reduceDIte, he₁, ↓reduceIte, B₁]) hOpt₁,
    hpush (fun s => by simp only [w₂, s.property, ↓reduceDIte])
      (fun e he₂ heS => by
        have he₁ : e ∉ M₁.E := fun h => heS (hfin.mem_toFinset.mpr ⟨h, he₂⟩)
        simp only [w₂, heS, ↓reduceDIte, he₁, ↓reduceIte, B₂]) hOpt₂⟩
  by_cases heS : e ∈ S
  · simp only [w₁, w₂, heS, ↓reduceDIte]
    exact hu_sum ⟨e, heS⟩
  · by_cases he₁ : e ∈ M₁.E <;> simp only [w₁, w₂, heS, ↓reduceDIte, he₁, ↓reduceIte] <;> ring

private theorem sum_freeOn_indep_iff {E : Type u} (M : Matroid E) (m : ℕ)
    (S : Finset (E ⊕ Fin m)) :
    (M.sum (Matroid.freeOn Set.univ)).Indep (S : Set (E ⊕ Fin m)) ↔
      M.Indep (S.toLeft : Set E) := by
  rw [Matroid.sum_indep_iff, Matroid.freeOn_indep_iff, and_iff_left (Set.subset_univ _)]
  congr! 1
  ext e
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_toLeft]

/-- **Frank's Unconstrained Pure-`ℤ` Weighted Two-Matroid Intersection Weight-Splitting Theorem**
([Frank1981]; [Edmonds1970]; [Schrijver2003]): for any two matroids `M₁, M₂ : Matroid E` with
finite common ground set `(M₁.E ∩ M₂.E).Finite` (allowing `M₁.E` and `M₂.E` individually to be
infinite) and any signed integer weights `w : E → ℤ`, there exist `I : Finset E` and
`w₁ w₂ : E → ℤ` with `w = w₁ + w₂` such that `I` is simultaneously `w₁`-optimal in `M₁` and
`w₂`-optimal in `M₂`. -/
theorem frank_weighted_matroid_intersection {E : Type u}
    (M₁ M₂ : Matroid E) (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsWeightOpt M₁ w₁ I ∧
      IsWeightOpt M₂ w₂ I := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let _ : DecidablePred (· ∈ M₁.E) := Classical.decPred _
  let S : Finset E := hfin.toFinset
  let emb : S ↪ E := Function.Embedding.subtype (· ∈ S)
  let N₁ : Matroid S := M₁.comap Subtype.val
  let N₂ : Matroid S := M₂.comap Subtype.val
  let n : ℕ := S.card
  let free : Matroid (Fin (n + 2)) := Matroid.freeOn Set.univ
  let wExt : S ⊕ Fin (n + 2) → ℤ := Sum.elim (w ∘ Subtype.val) (fun _ => 0)
  let I₀ : Finset (S ⊕ Fin (n + 2)) :=
    (∅ : Finset S).disjSum ((Finset.univ : Finset (Fin (n + 2))).erase (Fin.last (n + 1)))
  have hI₀_ind (N : Matroid S) : (N.sum free).Indep (I₀ : Set (S ⊕ Fin (n + 2))) :=
    (sum_freeOn_indep_iff N (n + 2) I₀).mpr (by
      simpa only [I₀, Finset.toLeft_disjSum, Finset.coe_empty] using N.empty_indep)
  obtain ⟨T, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection_finite (N₁.sum free) (N₂.sum free) wExt (k := n + 1)
      ⟨I₀, hI₀_ind N₁, hI₀_ind N₂, by simp [I₀]⟩
  let I : Finset S := T.toLeft
  let D : Finset (Fin (n + 2)) := T.toRight
  have hI₁ : N₁.Indep (I : Set S) := (sum_freeOn_indep_iff N₁ (n + 2) T).mp hOpt₁.left
  have hI₂ : N₂.Indep (I : Set S) := (sum_freeOn_indep_iff N₂ (n + 2) T).mp hOpt₂.left
  have hT_card : I.card + D.card = n + 1 :=
    Finset.card_toLeft_add_card_toRight.trans hOpt₁.right.left
  have hI_le : I.card ≤ n := by simpa only [Fintype.card_coe] using Finset.card_le_univ I
  obtain ⟨d₀, hd₀⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d₁, hd₁⟩ : Dᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]
    omega)
  have hswap_eq : ∀ d ∈ D, ∀ d' ∈ Dᶜ, u₁ (.inr d) = u₁ (.inr d') := fun d hd d' hd' => by
    have hd_T : Sum.inr d ∈ T := Finset.mem_toRight.mp hd
    have hd'_T : Sum.inr d' ∉ T := mt Finset.mem_toRight.mpr (Finset.mem_compl.mp hd')
    have hT'_left : (insert (Sum.inr d') (T.erase (Sum.inr d))).toLeft = I := by
      ext x
      simp [I, Finset.mem_toLeft, Finset.mem_erase]
    have hle₁ := isCardWeightOpt_swap_le hOpt₁ hd_T hd'_T
      ((sum_freeOn_indep_iff N₁ (n + 2) _).mpr (hT'_left.symm ▸ hI₁))
    have hle₂ := isCardWeightOpt_swap_le hOpt₂ hd_T hd'_T
      ((sum_freeOn_indep_iff N₂ (n + 2) _).mpr (hT'_left.symm ▸ hI₂))
    linarith [show u₁ (.inr d) + u₂ (.inr d) = 0 from hu_sum (.inr d),
      show u₁ (.inr d') + u₂ (.inr d') = 0 from hu_sum (.inr d')]
  let c : ℤ := u₁ (.inr d₀)
  have hu₁_inr (d : Fin (n + 2)) : u₁ (.inr d) = c :=
    if hd : d ∈ D then (hswap_eq d hd d₁ hd₁).trans (hswap_eq d₀ hd₀ d₁ hd₁).symm
    else (hswap_eq d₀ hd₀ d (Finset.mem_compl.mpr hd)).symm
  have hu₂_inr (d : Fin (n + 2)) : u₂ (.inr d) = -c := by
    linarith [show u₁ (.inr d) + u₂ (.inr d) = 0 from hu_sum (.inr d), hu₁_inr d]
  have hlift_opt (M : Matroid E) (u : S ⊕ Fin (n + 2) → ℤ) (s : ℤ) (w' : E → ℤ)
      (hw'_in : ∀ x : S, w' x.val = u (.inl x) - s)
      (hw'_out : ∀ e ∈ M.E, e ∉ S → w' e = 0)
      (hOpt : IsCardWeightOpt ((M.comap Subtype.val).sum free) u (n + 1) T)
      (hu_const : ∀ d : Fin (n + 2), u (.inr d) = s) :
      IsWeightOpt M w' (I.map emb) := by
    refine ⟨(comap_subtype_indep_iff M I).mp ((sum_freeOn_indep_iff _ (n + 2) T).mp hOpt.left),
      fun J hJ => ?_⟩
    let JS : Finset S := J.subtype (· ∈ S)
    have hJS_ind : (M.comap Subtype.val).Indep (JS : Set S) :=
      (comap_subtype_indep_iff M JS).mpr
        ((Finset.subtype_map (· ∈ S)).symm ▸
          hJ.subset (Finset.coe_subset.mpr (Finset.filter_subset _ J)))
    have hJS_le : JS.card ≤ n := by simpa only [Fintype.card_coe] using Finset.card_le_univ JS
    obtain ⟨DJ, _, hDJ_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (n + 2)))) (n := n + 1 - JS.card)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    let SJ : Finset (S ⊕ Fin (n + 2)) := JS.disjSum DJ
    have hSJ_le := hOpt.right.right SJ
      ((sum_freeOn_indep_iff _ (n + 2) SJ).mpr (by rwa [Finset.toLeft_disjSum]))
      (by rw [Finset.card_disjSum, hDJ_card]; omega)
    rw [Finset.sum_disjSum, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
      Finset.sum_congr rfl fun d _ => hu_const d, Finset.sum_congr rfl fun d _ => hu_const d,
      Finset.sum_const, Finset.sum_const, hDJ_card, nsmul_eq_mul, nsmul_eq_mul] at hSJ_le
    rw [← Finset.sum_filter_add_sum_filter_not J (· ∈ S), ← Finset.subtype_map (· ∈ S),
      Finset.sum_subtype_map_embedding fun x _ => hw'_in x,
      Finset.sum_eq_zero fun e he =>
        hw'_out e (hJ.subset_ground (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2,
      add_zero, Finset.sum_subtype_map_embedding fun x _ => hw'_in x]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hbal : ((n + 1 - JS.card : ℕ) : ℤ) + JS.card = T.toRight.card + T.toLeft.card := by
      dsimp only [I, D] at hT_card
      omega
    linarith [congrArg (· * s) hbal]
  let w₁ : E → ℤ := fun e =>
    if h : e ∈ S then u₁ (.inl ⟨e, h⟩) - c else if e ∈ M₁.E then 0 else w e
  let w₂ : E → ℤ := fun e =>
    if h : e ∈ S then u₂ (.inl ⟨e, h⟩) + c else if e ∈ M₁.E then w e else 0
  refine ⟨I.map emb, w₁, w₂, fun e => ?_,
    hlift_opt M₁ u₁ c w₁ (fun x => by simp only [w₁, x.property, ↓reduceDIte])
      (fun e he₁ heS => by simp only [w₁, heS, ↓reduceDIte, he₁, ↓reduceIte]) hOpt₁ hu₁_inr,
    hlift_opt M₂ u₂ (-c) w₂ (fun x => by simp only [w₂, x.property, ↓reduceDIte, sub_neg_eq_add])
      (fun e he₂ heS => by
        have he₁ : e ∉ M₁.E := fun h => heS (hfin.mem_toFinset.mpr ⟨h, he₂⟩)
        simp only [w₂, heS, ↓reduceDIte, he₁, ↓reduceIte]) hOpt₂ hu₂_inr⟩
  by_cases heS : e ∈ S
  · have : u₁ (.inl ⟨e, heS⟩) + u₂ (.inl ⟨e, heS⟩) = w e := hu_sum (.inl ⟨e, heS⟩)
    simp only [w₁, w₂, heS, ↓reduceDIte]
    linarith
  · by_cases he₁ : e ∈ M₁.E <;> simp [w₁, w₂, heS, he₁]

/-- **Strong integer min–max duality for weighted two-matroid intersection** ([Frank1981];
[Edmonds1970]; [Schrijver2003]):
`max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂)`, with
both primal maximum and integer dual minimum attained simultaneously. -/
theorem frank_maxWeight_eq_min_optSum {E : Type u}
    (M₁ M₂ : Matroid E) [M₁.Finite] [M₂.Finite] (w : E → ℤ) :
    (∀ (J : Finset E) (u₁ u₂ : E → ℤ),
      M₁.Indep (J : Set E) → M₂.Indep (J : Set E) → (∀ e : E, u₁ e + u₂ e = w e) →
      ∑ e ∈ J, w e ≤ maxIndepWeight M₁ u₁ + maxIndepWeight M₂ u₂) ∧
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ (∀ e : E, w₁ e + w₂ e = w e) ∧
      ∑ e ∈ I, w e = maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂ := by
  refine ⟨?_, ?_⟩
  · intro J u₁ u₂ hJ₁ hJ₂ hsum
    have hsplit : ∑ e ∈ J, w e = (∑ e ∈ J, u₁ e) + ∑ e ∈ J, u₂ e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => (hsum e).symm
    have h1 := sum_le_maxIndepWeight u₁ hJ₁
    have h2 := sum_le_maxIndepWeight u₂ hJ₂
    linarith
  · obtain ⟨I, w₁, w₂, hsum, hOpt₁, hOpt₂⟩ :=
      frank_weighted_matroid_intersection M₁ M₂ (M₁.ground_finite.inter_of_left M₂.E) w
    refine ⟨I, w₁, w₂, hOpt₁.left, hOpt₂.left, hsum, ?_⟩
    rw [maxIndepWeight_eq_of_isWeightOpt hOpt₁, maxIndepWeight_eq_of_isWeightOpt hOpt₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => (hsum e).symm

end GraphicMI.Cslib.Frank
