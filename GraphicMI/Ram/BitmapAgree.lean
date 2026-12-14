module

public import GraphicMI.Ram.BitmapMark

/-! Compare all endpoint occurrences with their vertex marks. This
rejects any nonbinary word and incompatible copies of a vertex. -/

@[expose] public section
namespace GraphicMI.Ram.Bitmap
open WordRAM WordRAM.Sep WordRAM.Std

variable {m n w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m)) (xs : List ℕ)

def canonical := ColorPath.bitmap G (ColorPath.decoded G xs)
def test := if xs = canonical G xs then 1 else 0
def same (i : ℕ) := ∀ j < i, xs[j]? = (canonical G xs)[j]?

@[simp] theorem canonical_length : (canonical G xs).length = m+m := List.length_ofFn

@[simp] theorem same_zero : same G xs 0 := by simp [same]

theorem same_step {i : ℕ} (hi : i < m+m) (hx : i < xs.length) (h : same G xs i)
    (he : xs[i] = (canonical G xs)[i]'(by simp [hi])) : same G xs (i+1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj'|rfl
  · exact h j hj'
  rw [List.getElem?_eq_getElem hx,List.getElem?_eq_getElem (by simp [hi]),he]

theorem match_count {i : ℕ} (hi : i < m+m) :
    (Restrict.bitmap (ColorPath.decoded G xs))[(names G)[i]'(by simp [hi])]'(by simp [names]) =
      (canonical G xs)[i]'(by simp [hi]) := by
  simp [names,Restrict.bitmap,canonical,ColorPath.bitmap]

theorem same_full (hx : xs.length = m+m) (h : same G xs (m+m)) : 1 = test G xs := by
  have he : xs = canonical G xs := by
    refine List.ext_getElem (by rw [hx,canonical_length]) fun i hi hi' => ?_
    have := h i (hi.trans_eq hx)
    rwa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.some.injEq] at this
  rw [test,ite_eq_left he]

theorem failed {i : ℕ} (hi : i < m+m) (hx : i < xs.length)
    (h : xs[i] ≠ (canonical G xs)[i]'(by simp [hi])) : 0 = test G xs := by
  rw [test,ite_eq_right]
  intro he
  exact h (List.getElem_of_eq he _)

def agreeSpec : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (b : ℕ) (u : ℕ),
    ⌜args = [m+m,s,b,u]⌝ * Assn.list s (names G) * Assn.list b xs *
      Assn.list u (Restrict.bitmap (ColorPath.decoded G xs))
  post _ args v := ⨆ (s : ℕ) (b : ℕ) (u : ℕ),
    ⌜args = [m+m,s,b,u] ∧ v = test G xs⌝ *
    Assn.list s (names G) * Assn.list b xs * Assn.list u (Restrict.bitmap (ColorPath.decoded G xs))

theorem agree_meets (hx : xs.length = m+m) (hw : 1 < 2^w) (hp : p.procs[f]? = some agree) :
    Meets w p f ((agreeSpec G xs).withCost fun _ _ => 95*m+20) := by
  have he := names_length G
  have hb := Restrict.bitmap_length (ColorPath.decoded G xs)
  sep_enter
  sep_for fun i => ⟨[m+m,s,b,u,i], i ≤ m+m ∧ same G xs i, 35*(m+m-i)+6,
    [Assn.list s (names G),Assn.list b xs,Assn.list u (Restrict.bitmap (ColorPath.decoded G xs))]⟩
  · have hlt := (lookup G hhi (ColorPath.decoded G xs)).1
    have hget := match_count G xs hhi
    sep_step
    · rw [hget] at hcond
      sep_run
      exact same_step G xs hhi (by omega) hinv_1 hcond
    · rw [hget] at hcond
      sep_run
      exact failed G xs hhi (by omega) hcond
  · sep_run
    exact same_full G xs hx hinv_1

end GraphicMI.Ram.Bitmap
