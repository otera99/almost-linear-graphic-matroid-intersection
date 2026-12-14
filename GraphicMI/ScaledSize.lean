module

public import GraphicMI.CouplingSize
public import GraphicMI.ScaledSplit
import Mathlib.Tactic.Linarith

/-! Size, capacities and costs in one split instance of §7. -/

public section

namespace GraphicMI.Gates

variable {E O D O' D' : Type*}
  [Fintype E] [Fintype O] [Fintype D] [Fintype O'] [Fintype D']

/-- The two choice arcs per edge and the extra arc linking the sinks
increase the constant factor in the size bound independently of u and v. -/
theorem split_fits (L : Gates E O D) (R : Gates E O' D') {n q : ℕ}
    (ι : ((E ⊕ Unit) ⊕ Node E O D ⊕ Node E O' D') ≃ Fin n)
    (σ : ScaledSplit.Arc E (Arc E O D) (Arc E O' D') ≃ Fin q)
    {u v M m d C : ℕ} {B : ℝ} {w : E ⊕ E → ℤ}
    (hM : 1 ≤ M) (hul : u ≤ M) (hvr : v ≤ M) (hw : ∀ e, (w e).natAbs ≤ C)
    (hu : (M : ℝ) + 2 ≤ (m + 2 : ℝ) ^ d) (hc : (C : ℝ) + 2 ≤ (m + 2 : ℝ) ^ d)
    (hB : 1 ≤ B * Real.log (m + 2))
    (he : Fintype.card E ≤ m) (ho : Fintype.card O ≤ m) (ho' : Fintype.card O' ≤ m)
    (hd : (Fintype.card D : ℝ) ≤ (m + 2 : ℝ) * (B * Real.log (m + 2)))
    (hd' : (Fintype.card D' : ℝ) ≤ (m + 2 : ℝ) * (B * Real.log (m + 2))) :
    Fits m (15 * B) d
      ((ScaledSplit.network (L.network u M) (R.network v M) M w).toInstance ι σ) := by
  have hx : (m : ℝ) + 2 ≤ ((m : ℝ) + 2) * (B * Real.log (m + 2)) :=
    le_mul_of_one_le_right (by positivity) hB
  have hnm := Fintype.card_congr ι
  have hqm := Fintype.card_congr σ
  simp only [Node, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_bool] at hnm
  simp only [ScaledSplit.Arc, Coupling.Arc, Arc, Connector, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_prod, Fintype.card_bool] at hqm
  have hn : n ≤ 3 + 5 * m + 2 * Fintype.card D + 2 * Fintype.card D' := by omega
  have hq : q + 2 ≤ 4 + 9 * m + 3 * Fintype.card D + 3 * Fintype.card D' := by omega
  refine CostNetwork.toInstance_fits _ _ _ ?_ ?_ ?_ ?_ hu hc
  · rintro (e | (a | b | j) | x | j)
    · exact hM
    · exact L.capacity_le hul a
    · exact R.capacity_le hvr b
    · exact le_rfl
    · exact hM
    · exact le_rfl
  · rintro (e | a | x | j)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simpa [ScaledSplit.network, Coupling.network] using hw x
    · exact Nat.zero_le _
  · have hn' := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at hn'
    linarith
  · have hq' := (Nat.cast_le (α := ℝ)).mpr hq
    push_cast at hq'
    linarith

end GraphicMI.Gates
