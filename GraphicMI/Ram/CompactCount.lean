module

public import GraphicMI.Ram.CompactNames

/-! Scanning the sorted pairs. The counter is the number of distinct
names seen so far, so the current compact id is the counter minus one. -/

@[expose] public section

namespace GraphicMI.Ram.Compact

variable {l : ℕ} (key : Fin l → ℕ)

def slots (i : ℕ) := (earlier i).map (permute key)
def seen (i : ℕ) := (slots key i).image key
def count (i : ℕ) := (seen key i).card
def prev (i : ℕ) := if hi : i-1 < l then key (permute key ⟨i-1,hi⟩) else 0
def lastKey (i : ℕ) := if i = 0 then 0 else prev key i

@[simp] theorem slots_zero : slots key 0 = ∅ := by simp [slots]
@[simp] theorem count_zero : count key 0 = 0 := by simp [count, seen]
@[simp] theorem lastKey_zero : lastKey key 0 = 0 := rfl

theorem lastKey_succ (i : Fin l) : lastKey key (i.val+1) = key (permute key i) := by
  simp [lastKey, prev]

@[simp] theorem slots_full : slots key l = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [slots]

@[simp] theorem count_full : count key l = (names key).card := by simp [count, seen, names]

theorem count_le (i : ℕ) : count key i ≤ l :=
  Finset.card_image_le.trans ((slots key i).card_le_univ.trans_eq (by simp))

theorem slots_succ (i : Fin l) :
    slots key (i.val+1) = insert (permute key i) (slots key i.val) := by
  rw [slots, slots, earlier_succ i, Finset.map_insert]

theorem seen_succ (i : Fin l) :
    seen key (i.val+1) = insert (key (permute key i)) (seen key i.val) := by
  rw [seen, seen, slots_succ key i, Finset.image_insert]

theorem count_succ (i : Fin l) :
    count key (i.val+1) = number key (key (permute key i)) + 1 := by
  let x := key (permute key i)
  have he : seen key (i.val+1) = insert x ((names key).filter (· < x)) := by
    rw [seen_succ, seen]
    ext y
    by_cases hy : y = x
    · subst y; simp [x]
    simp only [Finset.mem_insert, show y ≠ key (permute key i) from hy, hy, false_or,
      Finset.mem_filter]
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      exact ⟨mem_names _ _, lt_of_le_of_ne (permute_mono key
        (show k ≤ i from Nat.le_of_lt (earlier_mem.mp hk))) hy⟩
    · rintro ⟨hm,hlt⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨k, rfl⟩ := Finite.surjective_of_injective (permute key).injective j
      have hk : k < i := lt_of_not_ge (fun h => (not_le_of_gt hlt) (permute_mono key h))
      exact Finset.mem_image_of_mem key (Finset.mem_map.mpr ⟨k, earlier_mem.mpr hk, rfl⟩)
  rw [count, he, Finset.card_insert_of_notMem (by simp)]
  rfl

theorem count_first (i : Fin l) (hz : i.val = 0) : count key (i.val+1) = 1 := by
  rw [count, seen_succ key i, hz]
  simp [seen]

theorem count_more (i : Fin l) (h : lastKey key i.val < key (permute key i)) :
    count key (i.val+1) = count key i.val + 1 := by
  rw [count, seen_succ key i]
  apply Finset.card_insert_of_notMem
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
  have hki := earlier_mem.mp hk
  let p : Fin l := ⟨i.val - 1, by omega⟩
  have hp : lastKey key i.val = key (permute key p) := by
    simp [lastKey, prev, p, show i.val ≠ 0 by omega, show i.val - 1 < l by omega]
  have hle : key (permute key k) ≤ key (permute key p) :=
    permute_mono key (show k.val ≤ p.val by unfold p; simp; omega)
  exact (not_le_of_gt h) (he ▸ hp.symm ▸ hle)

theorem count_same (i : Fin l) (hi : i.val ≠ 0)
    (h : key (permute key i) ≤ lastKey key i.val) :
    count key (i.val+1) = count key i.val := by
  rw [count, seen_succ key i]
  let p : Fin l := ⟨i.val - 1, by omega⟩
  have hp : lastKey key i.val = key (permute key p) := by
    simp [lastKey, prev, p, hi, show i.val - 1 < l by omega]
  have hpi : p.val < i.val := by unfold p; simp; omega
  have he : key (permute key p) = key (permute key i) :=
    le_antisymm (permute_mono key (show p ≤ i from hpi.le)) (h.trans_eq hp)
  have hm : key (permute key i) ∈ seen key i.val := Finset.mem_image.mpr
    ⟨permute key p, Finset.mem_map.mpr ⟨p, earlier_mem.mpr hpi, rfl⟩, he⟩
  exact congrArg Finset.card (Finset.insert_eq_of_mem hm)

end GraphicMI.Ram.Compact
