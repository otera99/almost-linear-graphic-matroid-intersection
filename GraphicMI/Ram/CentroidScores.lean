module

public import GraphicMI.Ram.CentroidMass

/-!
# Nonnegative machine encodings for signed reroot scores

Use a common offset of 2 n² on each unvisited vertex. Each transfer
changes a score by at most 2 n and every discovery order has at most
n edges. No reset on the whole graph is needed between regions.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Median

open LGraph TreeCuts

variable {E : Type*} {n : ℕ} {G : LGraph (Fin n) E} {T : Finset E} {U : Finset (Fin n)}
  {r : Fin n} {es : Pairs n}

def offset (n : ℕ) := 2 * n * n
def delta (s : Counts n) (d : ℕ) (es : Pairs n) := reroot d (fun x => s x) es
def word (z s : Counts n) (d : ℕ) (es : Pairs n) (x : Fin n) :=
  ((z x : ℤ) + delta s d es x).toNat

theorem delta_step (s : Counts n) (d : ℕ) (es : Pairs n) (x y : Fin n) :
    delta s d ((x,y)::es) = Function.update (delta s d es) y
      (delta s d es x + d - 2*(s y : ℤ)) := by
  simp [delta,reroot]

theorem delta_bound (s : Counts n) (d : ℕ) (hd : d ≤ n) (hs : ∀ x, s x ≤ n)
    (es : Pairs n) (x : Fin n) :
    - (2*(n:ℤ)*es.length) ≤ delta s d es x ∧ delta s d es x ≤ 2*(n:ℤ)*es.length := by
  induction es generalizing x with
  | nil => simp [delta,reroot]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [delta_step,List.length_cons]
    have hh := hs b
    push_cast
    rw [mul_add,mul_one]
    by_cases he : x = b
    · subst x
      rw [Function.update_self]
      have := ih a
      omega
    · rw [Function.update_of_ne he]
      have := ih x
      omega

theorem encoded (z s : Counts n) (d : ℕ) (hd : d ≤ n) (hs : ∀ x, s x ≤ n)
    (es : Pairs n) (hl : es.length ≤ n) {x : Fin n} (hx : z x = offset n) :
    (word z s d es x : ℤ) = offset n + delta s d es x ∧ word z s d es x ≤ 4*n*n := by
  have h := delta_bound s d hd hs es x
  have hm : 2*(n : ℤ)*es.length ≤ 2*(n : ℤ)*n :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) (by omega)
  unfold word
  rw [hx]
  unfold offset
  push_cast
  have he : ((4*n*n : ℕ) : ℤ) = 2*(2*(n:ℤ)*n) := by push_cast; ring
  omega

theorem word_step (z s : Counts n) (d : ℕ) (hd : d ≤ n) (hs : ∀ x, s x ≤ n)
    (es : Pairs n) (hl : es.length < n) (x y : Fin n)
    (hx : z x = offset n) (hy : z y = offset n) :
    word z s d es x + d ≤ 4*n*n+n ∧
    2*s y ≤ word z s d es x + d ∧
    word z s d ((x,y)::es) = Function.update (word z s d es) y (word z s d es x+d-2*s y) := by
  obtain ⟨ha,hb⟩ := encoded z s d hd hs es hl.le hx
  have hc := (encoded z s d hd hs ((x,y)::es) hl hy).1
  rw [delta_step,Function.update_self] at hc
  refine ⟨by omega,by omega,?_⟩
  funext i
  by_cases hi : i = y
  · subst i
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne hi,word,delta_step,Function.update_of_ne hi]
    rfl

theorem word_inert (h : Order G T r U es) (z s : Counts n) (d : ℕ) {x : Fin n} (hx : x ∉ U) :
    word z s d es x = z x := by
  induction h with
  | initial => simp [word,delta,reroot]
  | @attach W l a b _ _ _ _ ih =>
    have hn : x ≠ b := fun he => hx (Finset.mem_insert.mpr (Or.inl he))
    rw [word,delta_step,Function.update_of_ne hn]
    exact ih (fun hm => hx (Finset.mem_insert_of_mem hm))

theorem delta_eq (h : Order G T r U es) (s : Counts n) (d : ℕ)
    (w : Fin n → ℤ) (hs : ∀ x ∈ U, (s x : ℤ) = w x) :
    delta s d es = reroot d w es := by
  induction h with
  | initial => rfl
  | @attach W l x y _ _ _ _ ih =>
    rw [delta_step,ih (fun _ hx => hs _ (Finset.mem_insert_of_mem hx)),hs _ (Finset.mem_insert_self _ _)]
    simp [reroot]

theorem result (h : Order G T r U es) (s : Counts n) (hs : ∀ x ∈ U, s x = 1) :
    best (delta (sizes s es) (es.length+1) es) r es = selectMedian r es := by
  have he := delta_eq h (sizes s es) (es.length+1) (collect es (fun _ => 1))
    (size_eq h s (fun _ => 1) (by intro x hx; simp [hs _ hx]))
  rw [he,selectMedian,Nat.cast_add,Nat.cast_one]

end GraphicMI.Ram.CentroidRoots.Median
