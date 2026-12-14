module

public import GraphicMI.Ram.FlowCall

/-! The encoder uses only small words on all networks admitted by the
solver accounting. The sum of bit lengths also fits in one host word. -/

@[expose] public section
namespace GraphicMI.Ram
open MinCostFlow

variable {I : Instance} {M : ℕ}

theorem field_magnitude (hv : I.IsValid) (hn : I.n ≤ M) (hm : I.m ≤ M)
    (hu : I.maxCapacity ≤ M) (hc : I.maxCost ≤ M) (x : Field) (hx : x ∈ fields I) :
    x.val.natAbs ≤ M := by
  simp only [fields,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨e,he,hx⟩ | ⟨z,hz,rfl⟩
  · exact hn
  · exact hm
  · have cap : max e.lower.natAbs e.upper.natAbs ≤ M := by
      apply le_trans _ hu
      exact le_fold_max (List.mem_append_left _ (List.mem_map_of_mem he))
    have cost : e.cost.natAbs ≤ M := by
      apply le_trans _ hc
      exact le_fold_max (List.mem_map_of_mem he)
    obtain ⟨ht,hh⟩ := hv.1 e he
    simp only [edgeFields,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ht.le.trans hn
    · exact hh.le.trans hn
    · exact (le_max_left _ _).trans cap
    · exact (le_max_right _ _).trans cap
    · exact cost
  · apply le_trans _ hu
    exact le_fold_max (List.mem_append_right _ (List.mem_map_of_mem hz))

theorem Field.rows_bound (xs : List Field) (h : ∀ x ∈ xs, x.val.natAbs ≤ M) :
    ∀ y ∈ Field.rows xs, y ≤ M + 1 := by
  intro y hy
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
  have hm := h x hx
  simp only [Field.record,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl
  · cases x <;> simp [Field.code]
  · unfold signWord
    split <;> omega
  · omega

theorem Field.total_bound (xs : List Field) (h : ∀ x ∈ xs, x.val.natAbs ≤ M) :
    Field.total xs ≤ xs.length * (M+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Field.total_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (M+2)]
    have h₁ := (Nat.log_le_self 2 _).trans (h x List.mem_cons_self)
    exact Nat.add_le_add (Nat.add_le_add_right h₁ _) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem base_bound (hv : I.IsValid) (hn : I.n ≤ M) (hm : I.m ≤ M)
    (hu : I.maxCapacity ≤ M) (hc : I.maxCost ≤ M) :
    2^I.limbWidth ≤ 100 * (M+2)^2 := by
  have ha := Field.total_bound _ (field_magnitude hv hn hm hu hc)
  rw [fields_total,fields_length I hv] at ha
  have hb : I.bitLength ≠ 0 := by unfold Instance.bitLength intBits; omega
  have ht := Nat.pow_log_le_self 2 hb
  rw [Instance.limbWidth,pow_succ]
  have h₁ := Nat.mul_le_mul_right (M+2) (show 2 + I.m*5 + I.n ≤ 6*(M+2) by omega)
  nlinarith

end GraphicMI.Ram
