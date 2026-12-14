module

public import GraphicMI.Ram.BitmapAgree
public import WordRAM.Contract

/-! Linear-time density and endpoint consistency test on untrusted masks. -/

@[expose] public section
namespace GraphicMI.Ram.Bitmap
open WordRAM WordRAM.Sep WordRAM.Std Density

variable {m n w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m)) (xs : List ℕ)

theorem columns (s : ℕ) :
    Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G) = Assn.list s (names G) := by
  rw [names,ends_columns,list_join s (src_length G)]

theorem good_empty (hx : xs.length = m+m) (a : ℕ) (h : m = 0) :
    1 = bit G a xs := by
  rw [eq_comm,bit_iff]
  exact ⟨List.ext_getElem (by simp [hx]) fun i hi _ => by omega,by omega⟩

theorem not_matched (a : ℕ) (h : test G xs = 0) : 0 = bit G a xs := by
  rw [bit,ite_eq_right]
  intro hv
  rw [test,ite_eq_left (show xs = canonical G xs from hv.1)] at h
  contradiction

theorem matched (a : ℕ) (hm : m ≠ 0) (h : test G xs ≠ 0) :
    status (a-1) (ColorPath.decoded G xs).card (G.internal (ColorPath.decoded G xs)).card =
      bit G a xs := by
  have he : xs = canonical G xs := by
    by_contra hn
    exact h (ite_eq_right hn)
  simp only [bit,Valid,eq_true (show xs = ColorPath.bitmap G (ColorPath.decoded G xs) from he),
    true_and,Nat.pos_of_ne_zero hm,forall_true_left,status,LGraph.Dense]

theorem product_bound {a : ℕ} (ha : a ≤ m) (hm : 2*m*m+2 < 2^w) :
    (a-1)*((ColorPath.decoded G xs).card-1) < 2^w := by
  have ht := marked_le G xs (m+m)
  rw [marked_full] at ht
  refine lt_of_le_of_lt (Nat.mul_le_mul (by omega : a-1 ≤ m)
    (by omega : (ColorPath.decoded G xs).card-1 ≤ 2*m)) ?_
  rw [Nat.mul_comm m (2*m)]
  omega

set_option maxHeartbeats 1200000 in
theorem check_meets (h : xs.length = m+m) (hp : p.HasAt f (code f)) :
    Meets w p f ((spec G xs w).withCost fun _ _ => time m) := by
  have h0 : p.procs[f]? = some (check (f+1) (f+2) (f+3) (f+4)) := hp.head
  unfold time
  sep_enter ghost
  have h1 := mark_meets G xs h (p := p) (f := f+1) (by omega : 1 < 2^w) (hp 1 (by simp))
  have h2 := agree_meets G xs h (p := p) (f := f+2) (by omega : 1 < 2^w) (hp 2 (by simp))
  have h3 := edges_meets G (ColorPath.decoded G xs) (p := p) (f := f+3)
    (by omega : 1 < 2^w) (hp 3 (by simp))
  have h4 := judge_meets (p := p) (f := f+4) (by omega : 2 < 2^w) (hp 4 (by simp))
  have hprod := product_bound G xs (a := a) (by omega) (by omega : 2*m*m+2 < 2^w)
  sep_step
  · have hb := good_empty G xs h a hcond
    sep_run
  · sep_step
    sep_apply columns G s
    sep_step from ()
    sep_step from ()
    sep_apply (columns G s).symm
    subst j
    sep_step
    · have hb := not_matched G xs a hcond_1
      sep_run
    · have hb := matched G xs a hcond hcond_1
      sep_step
      sep_step from ()
      subst r
      sep_step from ()
      sep_run

end GraphicMI.Ram.Bitmap
