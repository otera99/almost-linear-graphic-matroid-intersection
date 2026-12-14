module

public import GraphicMI.Ram.EulerPrepare

/-! One stack traversal step, including stale darts and exhausted vertices. -/

@[expose] public section
namespace GraphicMI.Ram.Euler
open MaxFlow.Euler MaxFlow.Euler.Indexed

variable {V A : Type*} {n m : ℕ} (ev : V ≃ Fin n) (ea : A ≃ Fin m)
  (s : State V A) (ls : List ℕ)

def pos (n : ℕ) (s : State V A) := n-s.starts.length

def cursor : ℕ := (s.cursor.map (fun v => (ev v).val)).getD (pos n s)

def encode : Option Bool → ℕ
  | none => 0
  | some b => b.toNat+1

def marks (mark : A → Option Bool) := table ea (encode ∘ mark)
@[simp] theorem marks_length (mark : A → Option Bool) : (marks ea mark).length = m :=
  table_length _ _

theorem marks_set [DecidableEq A] (mark : A → Option Bool) (a : A) (b : Bool) :
    (marks ea mark).set (ea a).val (b.toNat+1) = marks ea (Function.update mark a (some b)) := by
  unfold marks
  rw [table_set]
  congr 1
  funext i
  by_cases hi : i = a <;> simp [hi,encode]

theorem marks_get (mark : A → Option Bool) (a : A) :
    (marks ea mark)[(ea a).val]'(by simp) = encode (mark a) := table_get _ _ _

structure Ready (ev : V ≃ Fin n) (ea : A ≃ Fin m) (ls : List ℕ) (s : State V A) : Prop where
  start : s.starts = (indices ev).drop (pos n s)
  stack : ∀ v, Chain ea ls (s.adj v)
  size : ls.length = 2*m

variable {ev ea ls s}

theorem Ready.take (h : Ready ev ea ls s) (hp : pos n s < n) :
    ∃ v vs, s.starts = v :: vs ∧ (ev v).val = pos n s := by
  have ht : pos n s < (indices ev).length := by rwa [length_indices]
  have he := h.start.trans (List.drop_eq_getElem_cons ht)
  exact ⟨_,_,he,by simp [indices]⟩

theorem cursor_eq {v : V} (hp : (ev v).val = pos n s) :
    cursor ev s = (ev (s.cursor.getD v)).val := by
  unfold cursor
  cases s.cursor <;> simp [hp]

theorem Ready.current (h : Ready ev ea ls s) (hp : pos n s < n) : cursor ev s < n := by
  obtain ⟨v,_,_,hv⟩ := h.take hp
  rw [cursor_eq hv]
  exact Fin.isLt _

theorem Ready.drain {v : V} {vs : List V} (h : Ready ev ea ls s) (he : s.starts = v::vs) :
    vs = (indices ev).drop (pos n s+1) ∧ n-vs.length = pos n s+1 := by
  have heq := h.start
  have hl : s.starts.length ≤ n := by
    calc
      _ = ((indices ev).drop (pos n s)).length := congrArg List.length heq
      _ ≤ n := by rw [List.length_drop,length_indices]; omega
  have hh := congrArg (List.drop 1) (he.symm.trans heq)
  rw [List.drop_drop] at hh
  refine ⟨hh,?_⟩
  unfold pos
  rw [he,List.length_cons] at hl ⊢
  omega

variable [DecidableEq V] [DecidableEq A] (tail head : A → V)

theorem Ready.advance (h : Ready ev ea ls s) :
    Ready ev ea ls (step tail head s) := by
  by_cases hp : pos n s < n
  · obtain ⟨v,vs,he,hv⟩ := h.take hp
    let u := s.cursor.getD v
    have hs : v :: vs = (indices ev).drop (n-(v::vs).length) := by
      simpa only [pos,he] using h.start
    simp only [step,he]
    cases hadj : s.adj (s.cursor.getD v) with
    | nil =>
      obtain ⟨hd,hn⟩ := h.drain he
      exact ⟨by change vs = (indices ev).drop (n-vs.length); rwa [hn],h.stack,h.size⟩
    | cons d ds =>
      have hc : ∀ x, Chain ea ls (Function.update s.adj u ds x) := by
        intro x
        by_cases hx : x = u
        · subst x
          rw [Function.update_self]
          have hh := h.stack (s.cursor.getD v)
          rw [hadj] at hh
          exact hh.2
        · rw [Function.update_of_ne hx]; exact h.stack x
      dsimp only
      cases s.mark d.1 <;> exact ⟨hs,hc,h.size⟩
  · have he : s.starts = [] := by
      rw [h.start]
      exact List.drop_eq_nil_of_le (by rw [length_indices]; omega)
    rwa [step,he]

theorem step_idle (h : Ready ev ea ls s) (hp : ¬pos n s < n) :
    step tail head s = s := by
  have he : s.starts = [] := by
    rw [h.start]
    exact List.drop_eq_nil_of_le (by rw [length_indices]; omega)
  rw [step,he]

theorem step_empty (h : Ready ev ea ls s) (hp : pos n s < n)
    (hd : (heads ev ea s.adj)[cursor ev s]'(by simp [h.current hp]) = 0) :
    let t := step tail head s
    pos n t = pos n s+1 ∧ cursor ev t = pos n s+1 ∧ t.adj = s.adj ∧ t.mark = s.mark := by
  obtain ⟨v,vs,he,hv⟩ := h.take hp
  obtain ⟨_,hn⟩ := h.drain he
  simp only [cursor_eq hv,heads_get] at hd
  have hnil : s.adj (s.cursor.getD v) = [] := by
    cases hh : s.adj (s.cursor.getD v) with
    | nil => rfl
    | cons => rw [hh,ptr] at hd; omega
  simp only [step,he,hnil]
  exact ⟨hn,hn,trivial,trivial⟩

theorem step_pop (h : Ready ev ea ls s) (hp : pos n s < n)
    (hd : (heads ev ea s.adj)[cursor ev s]'(by simp [h.current hp]) ≠ 0) :
    let t := step tail head s
    let p := (heads ev ea s.adj)[cursor ev s]'(by simp [h.current hp]) - 1
    ∃ d : A × Bool, p = slot ea d ∧ p < ls.length ∧ p / 2 = (ea d.1).val ∧ p % 2 = d.2.toNat ∧
      pos n t = pos n s ∧
      (heads ev ea s.adj).set (cursor ev s) (ls.getD p 0) = heads ev ea t.adj ∧
      (s.mark d.1 = none → cursor ev t = (ev (dst tail head d)).val ∧
        (marks ea s.mark).set (ea d.1).val (d.2.toNat+1) = marks ea t.mark) ∧
      (s.mark d.1 ≠ none → cursor ev t = cursor ev s ∧ t.mark = s.mark) := by
  obtain ⟨v,vs,he,hv⟩ := h.take hp
  simp only [cursor_eq hv,heads_get] at hd
  dsimp only
  simp only [cursor_eq hv,heads_get]
  cases hh : s.adj (s.cursor.getD v) with
  | nil => exact (hd (by rw [hh,ptr])).elim
  | cons d ds =>
    have hc := h.stack (s.cursor.getD v)
    rw [hh] at hc
    have ht : ls.getD (slot ea d) 0 = ptr ea ds := by rw [List.getD,hc.1]; rfl
    have hz : d.2.toNat ≤ 1 := by cases d.2 <;> decide
    rw [ptr,Nat.add_sub_cancel]
    refine ⟨d,rfl,by rw [h.size]; exact slot_lt ea d,by unfold slot; omega,
      by unfold slot; omega,?_,?_,?_,?_⟩
    · simp only [step,he,hh]; cases s.mark d.1 <;> simp [pos,he]
    · simp only [ht,heads_set,step,he,hh]; cases s.mark d.1 <;> rfl
    · intro hnone
      simp only [step,he,hh,hnone]
      exact ⟨rfl,marks_set ea _ _ _⟩
    · intro hsome
      obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hsome
      simp only [step,he,hh,hb]
      exact ⟨(by simpa only [cursor,pos,he] using cursor_eq hv),trivial⟩

end GraphicMI.Ram.Euler
