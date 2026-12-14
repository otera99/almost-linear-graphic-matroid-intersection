module

public import GraphicMI.Split
public import GraphicMI.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Integer price certificates

Two independently checkable maximum-weight conditions imply optimality on
the intersection. The construction below takes raw dual prices and the
central residual inequalities of §8.3, including zero and negative prices.
-/

@[expose] public section

namespace GraphicMI

variable {E : Type*} {P Q : Finset E → Prop} {a u v : E → ℤ} {F : Finset E}

structure PriceSplit (P Q : Finset E → Prop) (a : E → ℤ) (F : Finset E)
    (u v : E → ℤ) : Prop where
  left : P F
  right : Q F
  sum : ∀ e, u e + v e = a e
  maxLeft : ∀ J, P J → (∑ e ∈ J, u e) ≤ ∑ e ∈ F, u e
  maxRight : ∀ J, Q J → (∑ e ∈ J, v e) ≤ ∑ e ∈ F, v e

namespace PriceSplit

theorem optimal (h : PriceSplit P Q a F u v) (J : Finset E) (hp : P J) (hq : Q J) :
    (∑ e ∈ J, a e) ≤ ∑ e ∈ F, a e := by
  simpa only [← Finset.sum_add_distrib, h.sum] using
    add_le_add (h.maxLeft J hp) (h.maxRight J hq)

theorem of_optimum (hs : WeightSplitting P Q) (hP : P F) (hQ : Q F)
    (hopt : ∀ J, P J → Q J → (∑ e ∈ J, a e) ≤ ∑ e ∈ F, a e) :
    ∃ u v, PriceSplit P Q a F u v := by
  obtain ⟨I, u, v, hI, hI', hsum, hu, hv⟩ := hs a
  have le : (∑ e ∈ I, u e) + (∑ e ∈ I, v e) ≤
      (∑ e ∈ F, u e) + (∑ e ∈ F, v e) := by
    simpa only [← Finset.sum_add_distrib, hsum] using hopt I hI hI'
  have h₁ := hu F hP
  have h₂ := hv F hQ
  exact ⟨u, v, hP, hQ, hsum, fun J hJ => (hu J hJ).trans (by omega),
    fun J hJ => (hv J hJ).trans (by omega)⟩

def first (a d : E → ℤ) (e : E) : ℤ := min (a e) (max 0 (d e))

def second (a d : E → ℤ) (e : E) : ℤ := a e - first a d e

private theorem nonneg_on {d : E → ℤ}
    (mono : ∀ ⦃J K⦄, J ⊆ K → P K → P J) (hF : P F)
    (h : ∀ J, P J → (∑ e ∈ J, d e) ≤ ∑ e ∈ F, d e) (e : E) (he : e ∈ F) :
    0 ≤ d e := by
  classical
  have hle := h _ (mono (Finset.erase_subset e F) hF)
  have := Finset.add_sum_erase F d he
  omega

private theorem of_comparison {d w : E → ℤ}
    (mono : ∀ ⦃J K⦄, J ⊆ K → P K → P J)
    (h : ∀ J, P J → (∑ e ∈ J, d e) ≤ ∑ e ∈ F, d e)
    (hin : ∀ e ∈ F, max 0 (d e) ≤ w e) (hout : ∀ e ∉ F, w e ≤ max 0 (d e))
    (J : Finset E) (hJ : P J) : (∑ e ∈ J, w e) ≤ ∑ e ∈ F, w e := by
  classical
  let p (e : E) := max 0 (d e)
  have htr : (∑ e ∈ J, p e) ≤ ∑ e ∈ F, p e := by
    have ht := h _ (mono (Finset.filter_subset (fun e => 0 ≤ d e) J) hJ)
    have hle : (∑ e ∈ F, d e) ≤ ∑ e ∈ F, p e :=
      Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    simpa only [Finset.sum_filter, p, max_def] using ht.trans hle
  have l : (∑ e ∈ J \ F, w e) ≤ ∑ e ∈ J \ F, p e :=
    Finset.sum_le_sum fun e he => hout e (Finset.mem_sdiff.mp he).2
  have r : (∑ e ∈ F \ J, p e) ≤ ∑ e ∈ F \ J, w e :=
    Finset.sum_le_sum fun e he => hin e (Finset.mem_sdiff.mp he).1
  have eq (f : E → ℤ) : (∑ e ∈ J \ F, f e) + (∑ e ∈ F, f e) =
      (∑ e ∈ F \ J, f e) + (∑ e ∈ J, f e) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left,
      ← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_self_eq_union, Finset.sdiff_union_self_eq_union, Finset.union_comm]
  have := eq w
  have := eq p
  omega

theorem of_dual (hP : P F) (hQ : Q F)
    (monoP : ∀ ⦃J K⦄, J ⊆ K → P K → P J) (monoQ : ∀ ⦃J K⦄, J ⊆ K → Q K → Q J)
    (hu : ∀ J, P J → (∑ e ∈ J, u e) ≤ ∑ e ∈ F, u e)
    (hv : ∀ J, Q J → (∑ e ∈ J, v e) ≤ ∑ e ∈ F, v e)
    (hin : ∀ e ∈ F, u e + v e ≤ a e) (hout : ∀ e ∉ F, a e ≤ u e + v e) :
    PriceSplit P Q a F (first a u) (second a u) := by
  have h (e : E) (he : e ∈ F) : max 0 (u e) + max 0 (v e) ≤ a e := by
    rw [max_eq_right (nonneg_on monoP hP hu e he), max_eq_right (nonneg_on monoQ hQ hv e he)]
    exact hin e he
  refine ⟨hP, hQ, fun e => by simp [second], of_comparison monoP hu ?_ ?_,
    of_comparison monoQ hv ?_ ?_⟩
  · intro e he
    have := h e he
    unfold first
    omega
  · intro e _
    exact min_le_right _ _
  · intro e he
    have := h e he
    unfold second first
    omega
  · intro e he
    have := hout e he
    unfold second first
    omega

end PriceSplit

end GraphicMI
