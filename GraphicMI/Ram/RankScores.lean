module

public import GraphicMI.Ram.RankArray
public import GraphicMI.RealPacking

/-! Exact scores, with a tie assigned to every member of its class.
The cost oracle uses only pair comparisons. The weight oracle reverses
the comparison and also tests nonnegativity. -/

@[expose] public section

namespace GraphicMI.Ram.Rank

variable {E : Type*} {m : ℕ} (f : Fin m ≃ E) (a : E → ℝ)

def read (i : ℕ) : ℝ := if h : i < m then a (f ⟨i, h⟩) else 0

@[simp] theorem read_fin (i : Fin m) : read f a i.val = a (f i) := by simp [read]

noncomputable def costs : Queries :=
  ⟨fun i j => decide (read f a i ≤ read f a j), fun _ => true⟩

noncomputable def weights : Queries :=
  ⟨fun i j => decide (read f a j ≤ read f a i), fun i => decide (0 ≤ read f a i)⟩

theorem costs_total : Total (costs f a) := by
  constructor
  · simp [costs]
    exact fun _ _ _ => le_trans
  · simp [costs]
    exact fun _ _ => le_total _ _

theorem weights_total : Total (weights f a) := by
  constructor
  · simp [weights]
    exact fun _ _ _ h h' => h'.trans h
  · simp [weights]
    exact fun _ _ => le_total _ _

variable [Fintype E]

private theorem count_eq (p : ℕ → Bool) (P : E → Prop) [DecidablePred P]
    (hp : ∀ i : Fin m, p i ↔ P (f i)) :
    ((List.range m).filter p).length = (Finset.univ.filter P).card := by
  let S := ((List.range m).filter p).toFinset
  have hS (i) : i ∈ S ↔ i < m ∧ p i := by simp [S]
  rw [← List.toFinset_card_of_nodup ((show (List.range m).Nodup from List.nodup_range).filter p)]
  refine Finset.card_bij (fun i hi => f ⟨i, ((hS i).mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).mp ((hS i).mp hi).2⟩
  · intro i _ j _ hij
    exact congrArg Fin.val (f.injective hij)
  · intro x hx
    obtain ⟨i, rfl⟩ := f.surjective x
    exact ⟨i.val, (hS _).mpr ⟨i.isLt, (hp i).mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩

theorem rank_cost (i : Fin m) : (rank (costs f a) m i.val : ℤ) = costScore a (f i) := by
  have h := count_eq f ((costs f a).cmp i.val) (fun x => a (f i) ≤ a x)
    (fun j => by simp [costs])
  have hm : Fintype.card E = m := (Fintype.card_congr f).symm.trans (Fintype.card_fin m)
  have hle := (Finset.univ.filter fun x => a (f i) ≤ a x).card_le_univ.trans_eq hm
  have he : eligible (costs f a) m = m := by simp [eligible, costs]
  rw [rank, h, he, Nat.sub_sub_self hle]
  rfl

theorem rank_weight (i : Fin m) :
    (rank (weights f a) m i.val : ℤ) = clippedScore a (f i) := by
  let P := fun x => 0 ≤ a x
  let Q := fun x => a x ≤ a (f i)
  have hm : Fintype.card E = m := (Fintype.card_congr f).symm.trans (Fintype.card_fin m)
  have h := count_eq f ((weights f a).cmp i.val) Q (fun j => by simp [weights, Q])
  have he : eligible (weights f a) m = (Finset.univ.filter P).card :=
    count_eq f (weights f a).ok P (fun j => by simp [weights, P])
  have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have hle := (Finset.univ.filter Q).card_le_univ.trans_eq hm
  rw [Finset.card_univ, hm] at ht
  rw [rank, he, h]
  by_cases hi : 0 ≤ a (f i)
  · have hn : ((Finset.univ.filter Q).filter fun x => ¬P x) =
        Finset.univ.filter (fun x => ¬P x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hx => (lt_of_not_ge hx).le.trans hi
    have hl := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter Q) P
    rw [hn, Finset.filter_filter] at hl
    have hp : Finset.univ.filter (fun x => Q x ∧ P x) =
        Finset.univ.filter (fun x => P x ∧ Q x) := by ext; simp [and_comm]
    rw [hp] at hl
    unfold clippedScore weightScore
    rw [ite_eq_left hi, max_eq_right (Int.natCast_nonneg _)]
    unfold P Q at *
    omega
  · have hsub : Finset.univ.filter Q ⊆ Finset.univ.filter (fun x => ¬P x) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hx' =>
        hi (le_trans hx' (Finset.mem_filter.mp hx).2)⟩
    have := Finset.card_le_card hsub
    simp only [clippedScore, weightScore, ite_eq_right hi]
    omega

/-- All nonnegative eligible weights get strictly positive scores.
The remaining code 0 denotes the negative penalty -1. -/
def decode (n : ℕ) : ℤ := if n = 0 then -1 else n

theorem decode_weight (i : Fin m) : decode (rank (weights f a) m i.val) = weightScore a (f i) := by
  have h := rank_weight f a i
  unfold decode clippedScore at *
  by_cases hi : 0 ≤ a (f i)
  · have := positive_weightScore a hi
    split <;> omega
  · simp only [weightScore, ite_eq_right hi] at *
    split <;> omega

end GraphicMI.Ram.Rank
