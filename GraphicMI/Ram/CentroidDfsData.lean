module

public import GraphicMI.Ram.CentroidDart

/-! Output buffers are filled from the end, so no final reversal pass
is needed. Seen bits are shared by all regions of one level. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs

open LGraph TreeCuts Search Median

def buf (xs ys : List ℕ) := xs.take (xs.length - ys.length) ++ ys

@[simp] theorem buf_nil (xs : List ℕ) : buf xs [] = xs := by simp [buf]

@[simp] theorem buf_size {xs ys : List ℕ} (h : ys.length ≤ xs.length) :
    (buf xs ys).length = xs.length := by simp [buf]; omega

theorem buf_full {xs ys : List ℕ} (h : ys.length = xs.length) :
    buf xs ys = ys := by simp [buf,h]

theorem buf_put {xs ys : List ℕ} (h : ys.length < xs.length) {i : ℕ}
    (hi : i + 1 = xs.length - ys.length) (x : ℕ) :
    (buf xs ys).set i x = buf xs (x::ys) := by
  have h' : i < xs.length := by omega
  rw [buf,buf,← hi,List.take_add_one,List.getElem?_eq_getElem h',List.append_assoc,
    List.set_append_right _ _ (by simp),List.length_take,min_eq_left h'.le,
    Nat.sub_self,List.length_cons,show xs.length - (ys.length+1) = i from by omega]
  rfl

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {D : Darts n m k} {U : Finset (Fin n)} {r : Fin n}
  {adj : Fin n → List (Fin n)} {inc : Columns.Inc n m}
  {inside : Fin n → Bool} (v : Counts n)

theorem mark (s : State (Fin n)) (l es : Pairs n) (y : Fin n) :
    Function.update (flags s v) y 1 =
      flags ⟨Function.update s.seen y true,l,es⟩ v := by
  funext x
  by_cases he : x = y <;> simp [flags,he]

theorem start_mark (r : Fin n) (adj : Fin n → List (Fin n)) :
    Function.update v r 1 = flags (init adj r) v := by
  funext x
  by_cases he : x = r <;> simp [flags,he,init]

def doneFlags (U : Finset (Fin n)) (x : Fin n) := if x ∈ U then 1 else v x

variable (a : Counts n)

theorem completed (ha : Incidence G T adj) (hr : r ∈ U) (hd : Represents D adj inc)
    (hi : ∀ x, inside x = true ↔ x ∈ U) (hc : Connected G T U) :
    let s := (walk D adj inside r a (budget adj U)).state
    flags s v = doneFlags v U ∧ s.pairs.length = U.card-1 := by
  have h := sound ha hr hd hi hc a le_rfl
  obtain ⟨S,hv,hh⟩ := h.valid
  let s := (walk D adj inside r a (budget adj U)).state
  have hs : Order G T r U s.pairs := by rw [show s = _ from walk_state ..]; exact Search.order _ _ ha hi hc hr
  have hU : S = U := Finset.eq_of_subset_of_card_le hv.found
    (le_of_eq (hs.length.symm.trans hv.order.length))
  subst S
  exact ⟨by ext x; simp [flags,doneFlags,hv.seen], by rw [← hs.length,Nat.add_sub_cancel]⟩

end GraphicMI.Ram.CentroidRoots.Dfs
