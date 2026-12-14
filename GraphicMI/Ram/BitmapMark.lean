module

public import GraphicMI.Ram.BitmapContract

/-! Count distinct marked vertices by writing only cells indexed by
endpoint occurrences. The workspace may be much larger than m. -/

@[expose] public section
namespace GraphicMI.Ram.Bitmap
open WordRAM WordRAM.Sep WordRAM.Std Density

variable {m n w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m)) (xs : List ℕ)

def names := List.ofFn fun i => (ends G i).val
@[simp] theorem names_length : (names G).length = m+m := List.length_ofFn

def marked (i : ℕ) :=
  ((earlier i).filter fun j : Fin (m+m) => xs[j.val]? = some 1).image (ends G)

@[simp] theorem marked_zero : marked G xs 0 = ∅ := by simp [marked]
@[simp] theorem marked_full : marked G xs (m+m) = ColorPath.decoded G xs := by
  rw [marked,earlier_all]
  rfl

theorem marked_le (i : ℕ) : (marked G xs i).card ≤ m+m :=
  Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

theorem marked_step {i : ℕ} (hi : i < m+m) (hx : i < xs.length) :
    marked G xs (i+1) =
      if xs[i] = 1 then insert (ends G ⟨i,hi⟩) (marked G xs i) else marked G xs i := by
  rw [marked,earlier_succ ⟨i,hi⟩,Finset.filter_insert]
  simp only [List.getElem?_eq_getElem hx,Option.some.injEq]
  split <;> simp only [marked,Finset.image_insert]

theorem insert_mark (U : Finset (Fin n)) (v : Fin n) :
    (Restrict.bitmap U).set v.val 1 = Restrict.bitmap (insert v U) := by
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have hj' : j < n := by simpa using hj
  simp only [List.getElem_set,Restrict.bitmap,List.getElem_ofFn,Finset.mem_insert]
  by_cases h : v.val = j
  · subst j
    simp
  · have hn : (⟨j,hj'⟩ : Fin n) ≠ v := fun he => h (congrArg Fin.val he.symm)
    simp [h,hn]

theorem no_marks (u : ℕ) :
    Assn.free u n = Assn.list u (Restrict.bitmap (∅ : Finset (Fin n))) := by
  simp [Restrict.bitmap,List.ofFn_const]
  rfl

theorem lookup {i : ℕ} (hi : i < m+m) (U : Finset (Fin n)) :
    (names G)[i]'(by simp [hi]) < n ∧
    (Restrict.bitmap U)[(names G)[i]'(by simp [hi])]'(by simp [names]) =
      if ends G ⟨i,hi⟩ ∈ U then 1 else 0 := by
  simp [names,Restrict.bitmap]

def markSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (b : ℕ) (u : ℕ),
    ⌜args = [m+m,s,b,u]⌝ * Assn.list s (names G) * Assn.list b xs * Assn.free u n
  post _ args j := ⨆ (s : ℕ) (b : ℕ) (u : ℕ),
    ⌜args = [m+m,s,b,u] ∧ j = (ColorPath.decoded G xs).card⌝ *
    Assn.list s (names G) * Assn.list b xs * Assn.list u (Restrict.bitmap (ColorPath.decoded G xs))

set_option maxHeartbeats 1100000 in
theorem mark_meets (hx : xs.length = m+m) (hw : 1 < 2^w) (hp : p.procs[f]? = some mark) :
    Meets w p f ((markSpec G xs).withCost fun _ _ => 135*m+30) := by
  have he := names_length G
  sep_enter
  sep_apply no_marks (n := n) u
  sep_step
  sep_for fun i => ⟨[m+m,s,b,u,(marked G xs i).card,i], i ≤ m+m, 55*(m+m-i)+6,
    [Assn.list s (names G),Assn.list b xs,Assn.list u (Restrict.bitmap (marked G xs i))]⟩
  · have hb := Restrict.bitmap_length (marked G xs i)
    have hv := marked_step G xs hhi (by omega)
    obtain ⟨hlt,hget⟩ := lookup G hhi (marked G xs i)
    have hcnt := marked_le G xs (i+1)
    sep_step
    · rw [ite_eq_left hcond] at hv
      sep_step
      · have hh : ends G ⟨i,hhi⟩ ∉ marked G xs i := by
          intro hmem
          rw [hget,ite_eq_left hmem] at hcond_1
          contradiction
        have hcard : (marked G xs (i+1)).card = (marked G xs i).card+1 := by
          rw [hv,Finset.card_insert_of_notMem hh]
        have hs : (Restrict.bitmap (marked G xs i)).set (names G)[i] 1 =
            Restrict.bitmap (marked G xs (i+1)) := by
          simp only [hv,names,List.getElem_ofFn]
          exact insert_mark _ _
        sep_run
      · have hh : ends G ⟨i,hhi⟩ ∈ marked G xs i := by
          by_contra hmem
          rw [hget,ite_eq_right hmem] at hcond_1
          contradiction
        rw [Finset.insert_eq_of_mem hh] at hv
        sep_run
    · rw [ite_eq_right hcond] at hv
      sep_run
  · sep_run

end GraphicMI.Ram.Bitmap
