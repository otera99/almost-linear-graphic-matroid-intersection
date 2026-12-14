module

public import GraphicMI.Ram.NormalizeSources
public import GraphicMI.Ram.SplitCheckCertified

/-! Restore the chosen forest and its signed price certificate.
Deleted labels have zero price on any side where they are not loops.
The contribution of a double loop goes to the left side. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open Child Restrict

variable {m n r : ℕ} (S : Finset (Fin m)) (i : Fin m)

theorem kept_at (hi : i ∈ S) : ∃ xs, Restrict.kept S m = Restrict.kept S i.val ++ i :: xs := by
  let ys := List.finRange m
  refine ⟨(ys.drop (i.val+1)).filter (fun e => decide (e ∈ S)),?_⟩
  have he : Restrict.kept S m = Restrict.kept S (i.val+1) ++ (ys.drop (i.val+1)).filter (fun e => decide (e ∈ S)) := by
    rw [kept_full]
    unfold Restrict.kept ys
    rw [← List.filter_append,List.take_append_drop]
  rw [he,kept_succ S _ i.isLt,Fin.eta,ite_eq_left hi,List.append_assoc]
  rfl

theorem rank_lt (hi : i ∈ S) : size S i.val < S.card := by
  obtain ⟨xs,h⟩ := kept_at S i hi
  rw [← size_full S,size,size,h,List.length_append,List.length_cons]
  omega

def place (hi : i ∈ S) : Fin S.card := ⟨size S i.val,rank_lt S i hi⟩

theorem index_place (hi : i ∈ S) : index S (place S i hi) = i := by
  obtain ⟨xs,h⟩ := kept_at S i hi
  simp [index,place,size,h]

theorem in_set (j : Fin S.card) : index S j ∈ S := by
  have h : index S j ∈ Finset.univ.map (index S) := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rwa [index_image] at h

theorem place_index (j : Fin S.card) (h : index S j ∈ S) : place S (index S j) h = j :=
  (index S).injective (index_place S _ h)

variable (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)

def restore (C : Certified (Fin (live G H).card)) : Certified (Fin m) where
  forest := C.forest.map (index (live G H))
  left e := if h : e ∈ live G H then C.left (place _ e h)
    else if G.src e = G.dst e then a e else 0
  right e := if h : e ∈ live G H then C.right (place _ e h)
    else if G.src e = G.dst e then 0 else a e

theorem restore_kept (C : Certified (Fin (live G H).card)) (j : Fin (live G H).card) :
    let e := index (live G H) j
    (restore G H a C).left e = C.left j ∧ (restore G H a C).right e = C.right j ∧
      (e ∈ (restore G H a C).forest ↔ j ∈ C.forest) := by
  dsimp only [restore]
  rw [dite_eq_left (in_set _ j),dite_eq_left (in_set _ j),place_index]
  exact ⟨rfl,rfl,Finset.mem_map' _⟩

theorem restore_bound (C : Certified (Fin (live G H).card)) {B : ℕ}
    (ha : ∀ i, (a i).natAbs ≤ B)
    (hl : ∀ j, (C.left j).natAbs ≤ B) (hr : ∀ j, (C.right j).natAbs ≤ B) (i : Fin m) :
    ((restore G H a C).left i).natAbs ≤ B ∧ ((restore G H a C).right i).natAbs ≤ B := by
  by_cases hi : i ∈ live G H
  · simp only [restore,dite_eq_left hi]
    exact ⟨hl _,hr _⟩
  · simp only [restore,dite_eq_right hi]
    split <;> simp [ha]

private theorem extend_max {F : Finset (Fin S.card)} {u : Fin S.card → ℤ} {v : Fin m → ℤ}
    (hs : ∀ j, v (index S j) = u j) (hz : ∀ i, G.src i ≠ G.dst i → i ∉ S → v i = 0)
    (h : ∀ I, (graph G S).Forest I → (∑ i ∈ I, u i) ≤ ∑ i ∈ F, u i)
    (J : Finset (Fin m)) (hJ : G.Forest J) :
    (∑ e ∈ J, v e) ≤ ∑ e ∈ F.map (index S), v e := by
  let I := Finset.univ.filter (fun i => index S i ∈ J)
  have he : I.map (index S) = S.filter (· ∈ J) := by
    have he := congrArg (Finset.filter (fun e => e ∈ J)) (index_image S)
    rw [Finset.filter_map] at he
    exact he
  have hsub : I.map (index S) ⊆ J := by
    rw [he]
    exact fun _ hi => (Finset.mem_filter.mp hi).2
  have heq : (∑ e ∈ I.map (index S), v e) = ∑ e ∈ J, v e := by
    refine Finset.sum_subset hsub (fun e he' ho => hz e (hJ.no_loop he') ?_)
    rw [he] at ho
    exact fun h => ho (Finset.mem_filter.mpr ⟨h,he'⟩)
  obtain ⟨_,hg⟩ := local_presentation G S
  rw [← heq,Finset.sum_map,Finset.sum_map]
  simp only [hs]
  exact h I ((hg.forest_iff I).mpr (hJ.mono hsub))

theorem restore_valid {C : Certified (Fin (live G H).card)}
    (h : C.Valid (graph G (live G H)) (graph H (live G H)) (a ∘ index (live G H))) :
    (restore G H a C).Valid G H a := by
  obtain ⟨_,hg⟩ := local_presentation G (live G H)
  obtain ⟨_,hh⟩ := local_presentation H (live G H)
  let D := restore G H a C
  have hv : PriceSplit G.Forest H.Forest a D.forest D.left D.right := by
    refine ⟨(hg.forest_iff _).mp h.2.left,(hh.forest_iff _).mp h.2.right,?_,?_,?_⟩
    · intro i
      by_cases hi : i ∈ live G H
      · simp only [D,restore,dite_eq_left hi, h.2.sum,Function.comp_apply,index_place]
      · simp only [D,restore,dite_eq_right hi]
        split <;> simp
    · exact extend_max _ G (v := D.left) (fun j => (restore_kept G H a C j).1) (by
        intro i hi hn
        simp only [D,restore,dite_eq_right hn,ite_eq_right hi]) h.2.maxLeft
    · exact extend_max _ H (v := D.right) (fun j => (restore_kept G H a C j).2.1) (by
        intro i hi hn
        have he : G.src i = G.dst i := by
          by_contra hf
          exact hn ((mem_live G H i).mpr ⟨hf,hi⟩)
        simp only [D,restore,dite_eq_right hn,ite_eq_left he]) h.2.maxRight
  exact ⟨⟨hv.left,hv.right,fun J hJ => hv.optimal J hJ.1 hJ.2⟩,hv⟩

end GraphicMI.Ram.Normalize
