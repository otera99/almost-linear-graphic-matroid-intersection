module

public import GraphicMI.Ram.ArborDecode
public import GraphicMI.Ram.Trim

/-! The output predicate of Theorem 2 is equivalent to two deterministic
checks on untrusted words. The upper bound a ≤ m forces the correct
answer on the empty graph even though its density test is vacuous. -/

@[expose] public section
namespace GraphicMI.Ram.ArborCheck
open ArborEntry Indexed.Validate

variable {m n a : ℕ} (G : LGraph (Fin n) (Fin m)) (xs ys : List ℕ)

theorem split_answer (hg : G.Loopless) (hx : xs.length = m) (hy : ys.length = m+m) :
    Answer G (a :: (xs ++ ys)) ↔
      a ≤ m ∧ Peel.valid G a xs ∧ Bitmap.Valid G a ys := by
  have hc : count (a :: (xs ++ ys)) = a := rfl
  have hr (i : Fin m) : (a :: (xs ++ ys)).getD (i.val+1) 0 = xs.getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hx]; omega),List.getElem_cons_succ,
      List.getElem_append_left (by omega),List.getD_eq_getElem _ _ (by omega)]
  let rows := fun j : Fin a => Finset.univ.filter (fun i : Fin m => xs.getD i.val 0 = j.val+1)
  have he : ArborEntry.row m (a :: (xs ++ ys)) = rows := by
    funext j
    ext i
    simp only [ArborEntry.row,rows,Finset.mem_filter,hr]
  have hd : (a :: (xs ++ ys)).drop (m+1) = ys := by
    rw [List.drop_succ_cons,← hx,List.drop_left]
  have hw : witness G (a :: (xs ++ ys)) = ColorPath.decoded G ys := by rw [witness,hd]
  constructor
  · intro h
    have hb := h.optimal _ (G.packing_singletons hg)
    rw [hc,Fintype.card_fin] at hb
    refine ⟨hb,⟨fun i => ?_,?_⟩,?_,?_⟩
    · simpa only [hr,hc] using h.index i
    · have hv := h.forest; rw [he] at hv; exact hv
    · simpa only [hd,hw] using h.canonical
    · simpa only [hc,hw] using h.dense
  rintro ⟨ha,⟨hi,hf⟩,hb,hden⟩
  have hs : Pairwise (fun i j => Disjoint (rows i) (rows j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro e h h'
    exact hij (Fin.ext (Nat.succ.inj ((Finset.mem_filter.mp h).2.symm.trans
      (Finset.mem_filter.mp h').2)))
  have hall (i : Fin m) : ∃ j, i ∈ rows j := by
    have := hi i
    exact ⟨⟨xs.getD i.val 0 - 1,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simp only; omega⟩⟩
  have cert : G.ArboricityCertificate a := by
    refine ⟨⟨rows,hf,hs,?_⟩,fun hm => ⟨_,hden (by simpa using hm)⟩,?_⟩
    · ext i
      simpa only [Finset.mem_biUnion,Finset.mem_univ,true_and,true_iff,iff_true] using hall i
    · simp only [Fintype.card_fin]
      omega
  refine ⟨by simp [hx,hy,Nat.add_assoc],fun i => ?_,?_,?_,?_,cert,
    fun _ h => cert.minimal h,?_,?_⟩
  · simpa only [hr,hc] using hi i
  · rw [he]; exact hf
  · rw [he]; exact hs
  · rw [he]; exact hall
  · rw [hw]; exact hden
  · rw [hw,hd]; exact hb

theorem result (hg : G.Loopless) (ha : a ≤ m) (hx : xs.length = m) (hy : ys.length = m+m) :
    bit (Answer G (a :: (xs ++ ys))) =
      bit (Peel.valid (Trim.graph G) a xs) * Bitmap.bit (Trim.graph G) a ys := by
  rw [split_answer G xs ys hg hx hy, Trim.peel]
  change _ = _ * bit (Bitmap.Valid (Trim.graph G) a ys)
  rw [Trim.valid, and_iff_right ha]
  by_cases h : Peel.valid G a xs
  · rw [and_iff_right h, bit_true h, one_mul]
  · rw [bit_false h,zero_mul,bit_false (fun t => h t.1)]

end GraphicMI.Ram.ArborCheck
