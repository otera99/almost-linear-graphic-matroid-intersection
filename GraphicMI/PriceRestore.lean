module

public import GraphicMI.PriceSplit
public import GraphicMI.PreprocessBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Restoring split prices for deleted loops and recovering the
unit-weight rank certificate of Remark 32. -/

@[expose] public section

namespace GraphicMI.LGraph

variable {V W X E : Type*} (G : LGraph V E) (H : LGraph W E)

section Restore

variable [DecidableEq V] [DecidableEq W] (a : E → ℤ)

/-- Assign the entire weight of a deleted loop to a side on which it is
a loop, preferring the left side when both are possible. -/
def extendPrice (u : G.Live H → ℤ) (e : E) : ℤ :=
  if h : G.Active H e then u ⟨e, h⟩ else if G.src e = G.dst e then a e else 0

private theorem max_extend (D : LGraph X E) (u : G.Live H → ℤ) (p : E → ℤ)
    (F : Finset (G.Live H)) (hmatch : ∀ e : G.Live H, p e.val = u e)
    (hzero : ∀ e, D.src e ≠ D.dst e → ¬ G.Active H e → p e = 0)
    (hmax : ∀ J, (D.restrict (G.embed H)).Forest J →
      (∑ e ∈ J, u e) ≤ ∑ e ∈ F, u e) (J : Finset E) (hJ : D.Forest J) :
    (∑ e ∈ J, p e) ≤ ∑ e ∈ F.map (G.embed H), p e := by
  have eq (S : Finset (G.Live H)) : (∑ e ∈ S.map (G.embed H), p e) = ∑ e ∈ S, u e := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun e _ => hmatch e)
  let J' := J.subtype (G.Active H)
  have hm : J'.map (G.embed H) = J.filter (G.Active H) := Finset.subtype_map _
  have hsub : J'.map (G.embed H) ⊆ J := hm ▸ Finset.filter_subset _ _
  have hs : (∑ e ∈ J'.map (G.embed H), p e) = ∑ e ∈ J, p e := by
    refine Finset.sum_subset hsub fun e he ho => hzero e (hJ.no_loop he) ?_
    rw [hm] at ho
    exact fun h => ho (Finset.mem_filter.mpr ⟨he, h⟩)
  rw [← hs, eq, eq]
  exact hmax _ ((D.forest_restrict _ _).mpr (hJ.mono hsub))

theorem extendPrice_spec {F : Finset (G.Live H)} {u v : G.Live H → ℤ}
    (h : PriceSplit (G.restrict (G.embed H)).Forest (H.restrict (G.embed H)).Forest
      (fun e => a e.val) F u v) :
    PriceSplit G.Forest H.Forest a (F.map (G.embed H)) (G.extendPrice H a u)
      (fun e => a e - G.extendPrice H a u e) := by
  refine ⟨(G.forest_restrict _ _).mp h.left, (H.forest_restrict _ _).mp h.right,
    fun e => by simp, G.max_extend H G u _ F ?_ ?_ h.maxLeft,
    G.max_extend H H v _ F ?_ ?_ h.maxRight⟩
  · intro e
    simp [extendPrice, e.property]
  · intro e hn hx
    simp [extendPrice, hx, hn]
  · intro e
    simp only [extendPrice, e.property, ↓reduceDIte]
    exact sub_eq_of_eq_add' (h.sum e).symm
  · intro e hn hx
    have he : G.src e = G.dst e := by
      by_contra h
      exact hx ⟨h, hn⟩
    simp [extendPrice, hx, he]

end Restore

private theorem price_rank [DecidableEq E] {F : Finset E} (D : LGraph X E) (p : E → ℤ) (T : Finset E)
    (hm : ∀ e, p e = if e ∈ T then 1 else 0)
    (hF : D.Forest F)
    (hmax : ∀ J, D.Forest J → (∑ e ∈ J, p e) ≤ ∑ e ∈ F, p e) :
    (∑ e ∈ F, p e) = (D.rank T : ℤ) := by
  have he (J : Finset E) : (∑ e ∈ J, p e) = ((J ∩ T).card : ℤ) := by
    simp only [hm, Finset.sum_boole, Finset.filter_mem_eq_inter]
  rw [he]
  apply Int.ofNat_inj.mpr
  refine le_antisymm ?_ (D.rank_le ?_)
  · classical
    have hi : D.Forest (F ∩ T) := hF.mono Finset.inter_subset_left
    unfold rank
    exact (le_of_eq (ite_eq_left hi).symm).trans (Finset.le_sup
      (f := fun J => if D.Forest J then J.card else 0)
      (Finset.mem_powerset.mpr Finset.inter_subset_right))
  · intro J hJ hj
    have := hmax J hj
    rw [he, he, Finset.inter_eq_left.mpr hJ] at this
    exact Int.ofNat_le.mp this

theorem rank_certificate [Fintype E] [DecidableEq E] {u v : E → ℤ} {F : Finset E}
    (h : PriceSplit G.Forest H.Forest (fun _ => 1) F u v)
    (hbin : ∀ e, u e = 0 ∨ u e = 1) :
    let S := Finset.univ.filter fun e => u e = 1
    F.card = G.rank S + H.rank (Finset.univ \ S) := by
  intro S
  have l := price_rank G u S (by
    intro e
    rcases hbin e with he | he <;> simp [S, he]) h.left h.maxLeft
  have r := price_rank H v (Finset.univ \ S) (by
    intro e
    have hsum := h.sum e
    rcases hbin e with he | he <;> simp [S, he] <;> omega) h.right h.maxRight
  have := congrArg₂ (· + ·) l r
  rw [← Finset.sum_add_distrib] at this
  simp only [h.sum, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

end GraphicMI.LGraph
