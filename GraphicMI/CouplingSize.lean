module

public import GraphicMI.CouplingSolver
public import GraphicMI.FlowTime
public import GraphicMI.Gates
import Mathlib.Tactic.Linarith

/-!
# Size promises for the coupled solver input

Numbering preserves the size, capacity and cost bounds. The two sides
can have unrelated node and arc types, and the scaled construction of
§9 only changes capacities.
-/

public section

namespace GraphicMI

namespace CostNetwork

variable {V A : Type*} {n q : ℕ} (N : CostNetwork V A) (ι : V ≃ Fin n) (σ : A ≃ Fin q)

theorem toInstance_maxCapacity {U : ℕ} (hU : ∀ a, N.cap a ≤ U) :
    (N.toInstance ι σ).maxCapacity ≤ U := by
  apply fold_max_le
  intro x hx
  rcases List.mem_append.mp hx with he | hd
  · obtain ⟨edge, hmem, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
    simpa [numberedEdge] using hU (σ.symm j)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
    have hz0 : z = 0 := (List.mem_replicate.mp hz).2
    simp [hz0]

theorem toInstance_maxCost {C : ℕ} (hC : ∀ a, (N.cost a).natAbs ≤ C) :
    (N.toInstance ι σ).maxCost ≤ C := by
  apply fold_max_le
  intro x hx
  obtain ⟨edge, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact hC (σ.symm j)

theorem toInstance_fits {U C m d : ℕ} {B : ℝ} (hU : ∀ a, N.cap a ≤ U)
    (hC : ∀ a, (N.cost a).natAbs ≤ C)
    (hn : (n : ℝ) ≤ (m + 2 : ℝ) * (B * Real.log (m + 2)))
    (hq : (q : ℝ) + 2 ≤ (m + 2 : ℝ) * (B * Real.log (m + 2)))
    (hu : (U : ℝ) + 2 ≤ (m + 2 : ℝ) ^ d) (hc : (C : ℝ) + 2 ≤ (m + 2 : ℝ) ^ d) :
    Fits m B d (N.toInstance ι σ) := by
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [toInstance_m]
    exact hq
  · exact (add_le_add_left (Nat.cast_le.mpr (N.toInstance_maxCapacity ι σ hU)) 2).trans hu
  · exact (add_le_add_left (Nat.cast_le.mpr (N.toInstance_maxCost ι σ hC)) 2).trans hc

end CostNetwork

namespace Gates

variable {E O D O' D' : Type*}

theorem capacity_le (L : Gates E O D) {k M : ℕ} (hk : k ≤ M) (a : Arc E O D) :
    L.capacity k M a ≤ M := by
  rcases a with a | a
  · exact hk
  · simp only [capacity]
    split <;> omega

variable [Fintype E] [Fintype O] [Fintype D] [Fintype O'] [Fintype D']

/-- A budget of B log(m+2) gate copies per original label suffices on
each side. All vertex and arc numberings have the same size guarantees. -/
theorem coupling_fits (L : Gates E O D) (R : Gates E O' D') {n q : ℕ}
    (ι : (Node E O D ⊕ Node E O' D') ≃ Fin n)
    (σ : Coupling.Arc E (Arc E O D) (Arc E O' D') ≃ Fin q)
    {k k' M m d C : ℕ} {B : ℝ} {w : E → ℤ}
    (hM : 1 ≤ M) (hk : k ≤ M) (hk' : k' ≤ M)
    (hw : ∀ e, (w e).natAbs ≤ C)
    (hu : (M : ℝ) + 2 ≤ (m + 2 : ℝ) ^ d) (hc : (C : ℝ) + 2 ≤ (m + 2 : ℝ) ^ d)
    (hB : 1 ≤ B * Real.log (m + 2))
    (he : Fintype.card E ≤ m) (ho : Fintype.card O ≤ m) (ho' : Fintype.card O' ≤ m)
    (hd : (Fintype.card D : ℝ) ≤ (m + 2 : ℝ) * (B * Real.log (m + 2)))
    (hd' : (Fintype.card D' : ℝ) ≤ (m + 2 : ℝ) * (B * Real.log (m + 2))) :
    Fits m (13 * B) d
      ((Coupling.network (L.network k M) (R.network k' M) M w).toInstance ι σ) := by
  have hx : (m : ℝ) + 2 ≤ ((m : ℝ) + 2) * (B * Real.log (m + 2)) :=
    le_mul_of_one_le_right (by positivity) hB
  have hnm := Fintype.card_congr ι
  have hqm := Fintype.card_congr σ
  rw [Fintype.card_sum, node_count, node_count, Fintype.card_fin] at hnm
  simp only [Coupling.Arc, Arc, Connector, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_prod, Fintype.card_bool] at hqm
  have hn : n ≤ 2 + 4 * m + 2 * Fintype.card D + 2 * Fintype.card D' := by omega
  have hq : q + 2 ≤ 3 + 7 * m + 3 * Fintype.card D + 3 * Fintype.card D' := by omega
  refine CostNetwork.toInstance_fits _ _ _ ?_ ?_ ?_ ?_ hu hc
  · rintro (a | b | e | u)
    · exact L.capacity_le hk a
    · exact R.capacity_le hk' b
    · exact hM
    · exact le_rfl
  · rintro (a | b | e | u)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simpa [Coupling.network] using hw e
    · exact Nat.zero_le _
  · have hn' := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at hn'
    linarith
  · have hq' := (Nat.cast_le (α := ℝ)).mpr hq
    push_cast at hq'
    linarith

end Gates

end GraphicMI
