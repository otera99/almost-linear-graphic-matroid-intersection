module

public import GraphicMI.Ram.IndexedCheck

/-!
# Verification of indexed packing witnesses

The packed vertex count and the operation bound use m alone, including
when k is much larger than m. A positive budget is needed only for
completeness of the total-index representation on unselected edges.
-/

@[expose] public section

namespace GraphicMI.Ram.Indexed
open WordRAM WordRAM.Std

variable {n m k : ℕ} (G : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)
  (S : Finset (Fin m))

theorem cost_le {s j : ℕ} (hs : s ≤ 2*m) (hj : j ≤ m) :
    cost m s j + 2 ≤ 8500 * (m+1) * (Nat.log 2 (m+2)+1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hp : m + m ≤ 2 ^ (Nat.log 2 (m+2) + 1 + 1) := by rw [pow_succ]; omega
  have hc : Nat.clog 2 (m+m) ≤ Nat.log 2 (m+2) + 2 := Nat.clog_le_of_le_pow hp
  have hl : Nat.log 2 s ≤ Nat.log 2 (m+2) + 2 := by
    apply (Nat.log_mono_right (b := 2) ((show s ≤ m+m by omega).trans hp)).trans_eq
    rw [Nat.log_pow (by decide)]
  unfold cost msortCost scanCost ufFindCost
  nlinarith [Nat.mul_le_mul hj hl, Nat.mul_le_mul_left m hc]

theorem selectedCount_iff : selectedCount G c S = S.card ↔ (graph G c).Forest S := by
  obtain ⟨v,hv⟩ := numbered_presents G c
  rw [selectedCount, selected_forest_iff, LGraph.forest_restrict, Restrict.index_image,
    hv.forest_iff]
  simp

theorem selectedCount_rank : selectedCount G c S = (graph G c).rank S := by
  obtain ⟨v,hv⟩ := numbered_presents G c
  have h := (Restrict.presents _ S hv).rank
  rw [Restrict.labels, Finset.map_refl,
    LGraph.rank_eq_of_spanningForest (selected_spanning _)] at h
  exact h.symm

theorem packing_iff_check (hk : 0 < k) :
    G.Packing k S ↔ ∃ c : Fin m → Fin k, selectedCount G c S = S.card := by
  simp only [packing_iff G S hk, selectedCount_iff]

theorem packing_map_iff_check {V E : Type*} [DecidableEq E] {H : LGraph V E}
    {v : Fin n ↪ V} {f : Fin m ↪ E} (h : Presents H G v f) (hk : 0 < k) :
    H.Packing k (S.map f) ↔ ∃ c : Fin m → Fin k, selectedCount G c S = S.card := by
  constructor
  · intro hP
    obtain ⟨b,hb⟩ := (LGraph.packing_iff_color hk).mp hP
    refine ⟨b ∘ f, (selectedCount_iff _ _ _).mpr ((map_iff h _ _).mpr ?_)⟩
    intro i
    simpa only [Finset.filter_map, Function.comp_def] using hb i
  · rintro ⟨c,hc⟩
    exact packing_of_map h ((selectedCount_iff G c S).mp hc)

theorem correct {V E : Type*} [DecidableEq E] {H : LGraph V E}
    {v : Fin n ↪ V} {f : Fin m ↪ E} (h : Presents H G v f)
    {d : ℕ} (hn : n ≤ 2*m) (hc : ∀ i, (c i).val ≤ (m+2)^d) (ω : ℕ → Bool) :
    let xs := input G c S
    wordSize 2 xs ≤ 2 * ((d+3) * (Nat.log 2 (m+2)+1) + 1) ∧
    ∃ r t, RunsTo (wordSize 2 xs) prog xs ω [r,S.card] t ∧
      t ≤ 8500 * (m+1) * (Nat.log 2 (m+2)+1) ∧
      r = (graph G c).rank S ∧
      (r = S.card ↔ ∀ i, H.Forest ((S.filter fun e => c e = i).map f)) ∧
      (r = S.card → H.Packing k (S.map f)) := by
  obtain ⟨t,hr,ht⟩ := runs G c S ω
  have hi := selectedCount_iff G c S
  refine ⟨bits G c S hn hc, _, t, hr, ht.trans (cost_le (vertices_le G c)
    (S.card_le_univ.trans_eq (by simp))), selectedCount_rank G c S,
    hi.trans (map_iff h c S), fun he => packing_of_map h (hi.mp he)⟩

end GraphicMI.Ram.Indexed
