module

public import GraphicMI.Ram.CentroidReroot

/-! Take the first strictly improving score in discovery order. This
keeps the traversal's specified tie rule when the tree has two medians. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Median

open LGraph TreeCuts WordRAM WordRAM.Sep WordRAM.Std

wram_def minimum (len,root,cs,z) {
  q := root
  for i in 0 .. len {
    y := mem[cs+(len-1-i)]
    if mem[z+y] < mem[z+q] { q := y }
  }
  return q
}

variable {E : Type*} {n : ℕ} {G : LGraph (Fin n) E} {T : Finset E} {U : Finset (Fin n)}
  {r : Fin n} {es : Pairs n}

theorem best_cons (f : Fin n → ℤ) (r : Fin n) (es : Pairs n) (e : Fin n × Fin n) :
    best f r (e::es) = if f e.2 < f (best f r es) then e.2 else best f r es := by
  simp [best]

theorem best_same (h : Order G T r U es) (f g : Fin n → ℤ)
    (hs : ∀ x ∈ U, ∀ y ∈ U, f x < f y ↔ g x < g y) :
    best f r es = best g r es := by
  induction h with
  | initial => rfl
  | @attach W l x y ho _ _ _ ih =>
    have he := ih (fun _ hx _ hy => hs _ (Finset.mem_insert_of_mem hx)
      _ (Finset.mem_insert_of_mem hy))
    rw [best_cons,best_cons,he]
    exact if_congr (hs _ (Finset.mem_insert_self _ _)
      _ (Finset.mem_insert_of_mem (best_spec ho g).1)) rfl rfl

def low (z : Counts n) (r : Fin n) (es : Pairs n) := best (fun i => z i) r es

theorem low_step (z : Counts n) (r : Fin n) (es : Pairs n) (i : ℕ) (hi : i < es.length) :
    low z r (block es (i+1)) =
      if z es[es.length-1-i].2 < z (low z r (block es i)) then es[es.length-1-i].2
      else low z r (block es i) := by
  rw [block_step _ _ hi]
  simp [low,best_cons]
  rfl

theorem median (h : Order G T r U es) (z s : Counts n) (hs : ∀ x, s x ≤ n)
    (hz : ∀ x ∈ U, z x = offset n) (hu : ∀ x ∈ U, s x = 1) :
    low (word z (sizes s es) (es.length+1) es) r es = selectMedian r es := by
  have hd : es.length + 1 ≤ n := h.length.trans_le (U.card_le_univ.trans_eq (by simp))
  have hh (x : Fin n) (hx : x ∈ U) :=
    (encoded z (sizes s es) (es.length+1) hd (region_bound h s hs hu) es (by omega) (hz x hx)).1
  rw [← result h s hu]
  refine best_same h _ _ (fun x hx y hy => ?_)
  rw [hh x hx,hh y hy,add_lt_add_iff_left]

variable (z : Counts n) (r : Fin n) (es : Pairs n)

def lowSpec : Spec Unit where
  pre _ args := ⨆ (cs : ℕ) (b : ℕ),
    ⌜args = [es.length,r.val,cs,b]⌝ * Assn.list cs (child es) * Assn.list b (List.ofFn z)
  post _ args ret := ⨆ (cs : ℕ) (b : ℕ),
    ⌜args = [es.length,r.val,cs,b] ∧ ret = (low z r es).val⌝ *
    Assn.list cs (child es) * Assn.list b (List.ofFn z)

@[simp] theorem low_nil : low z r [] = r := rfl

set_option maxHeartbeats 800000 in
theorem minimum_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some minimum) :
    Meets w p f ((lowSpec z r es).withCost fun _ _ => 54*es.length+20) := by
  have hcs := child_length es
  have ha : (List.ofFn z).length = n := List.length_ofFn
  sep_enter
  sep_step
  sep_for (fun i (y : ℕ) =>
    ⟨[es.length,r.val,cs,b,(low z r (block es i)).val,i,y],i ≤ es.length,
     40*(es.length-i)+6,[Assn.list cs (child es),Assn.list b (List.ofFn z)]⟩) with t
  · have hy : (child es)[es.length-1-i] = es[es.length-1-i].2.val := by simp [child]
    have hk := (low z r (block es i)).isLt
    have hl := es[es.length-1-i].2.isLt
    sep_step
    rw [hy] at hy_1
    subst y
    sep_step
    · simp only [List.getElem_ofFn,Fin.eta] at hcond
      rw [low_step z r es i hhi,ite_eq_left hcond]
      sep_run
    · simp only [List.getElem_ofFn,Fin.eta] at hcond
      rw [low_step z r es i hhi,ite_eq_right (not_lt_of_ge hcond)]
      sep_run
  · sep_run

end GraphicMI.Ram.CentroidRoots.Median
