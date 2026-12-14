module

public import GraphicMI.Ram.PeelMath
import Mathlib.Data.List.OfFn

/-! Start with a sweep through all endpoint occurrences. When a
degree-one vertex is encountered, delete its unique edge and inspect
the opposite endpoint immediately. Only this neighbor can have become
a new leaf. There are at most 2m advances and m deletions. -/

@[expose] public section
namespace GraphicMI.Ram.Peel

variable {m : ℕ} (G : LGraph ℕ (Fin m)) {S : Finset (Fin m)} {x : ℕ}

theorem insert_mass {e : Fin m} (he : e ∉ S) (v : ℕ) :
    mass G (insert e S) v = mass G S v +
      (if G.src e = v ∨ G.dst e = v then value e else 0) := by
  rw [mass,edges,Finset.filter_insert]
  split
  next h =>
    have hs : e ∉ edges G S v := fun hv => he ((edge_mem G S v e).mp hv).1
    unfold edges at hs
    rw [Finset.sum_insert hs,add_comm]
    rfl
  next h => simp [mass,edges]

theorem erase_mass {e : Fin m} (he : e ∈ S) (v : ℕ) :
    mass G (S.erase e) v = mass G S v -
      (if G.src e = v ∨ G.dst e = v then value e else 0) := by
  have h := insert_mass (S := S.erase e) G (Finset.notMem_erase e S) v
  rw [Finset.insert_erase he] at h
  omega

theorem unique (h : leaf G S x) : ∃ e, edges G S x = {e} :=
  Finset.card_eq_one.mp ((leaf_iff G S x).mp h)

noncomputable def edge (h : leaf G S x) := (unique G h).choose

theorem edge_spec (h : leaf G S x) :
    edges G S x = {edge G h} ∧ edge G h ∈ S ∧ mass G S x = value (edge G h) := by
  have he : edges G S x = {edge G h} := (unique G h).choose_spec
  exact ⟨he,((edge_mem G S x _).mp (by simp [he])).1,by simp [mass,he]⟩

noncomputable def other (h : leaf G S x) := G.src (edge G h) + G.dst (edge G h) - x

theorem pair (h : leaf G S x) :
    (G.src (edge G h) = x ∧ G.dst (edge G h) = other G h) ∨
    (G.dst (edge G h) = x ∧ G.src (edge G h) = other G h) := by
  have he := ((edge_mem G S x (edge G h)).mp (by simp [(edge_spec G h).1])).2
  unfold other
  omega

theorem other_ne (hg : G.Loopless) (h : leaf G S x) : other G h ≠ x := by
  have := hg (edge G h)
  have := pair G h
  omega

theorem erase_zero (h : leaf G S x) : mass G (S.erase (edge G h)) x = 0 := by
  obtain ⟨_,he,hm⟩ := edge_spec G h
  have hi : G.src (edge G h) = x ∨ G.dst (edge G h) = x := by have := pair G h; tauto
  rw [erase_mass G he,ite_eq_left hi,hm,Nat.sub_self]

theorem erase_other (h : leaf G S x) :
    mass G (S.erase (edge G h)) (other G h) = mass G S (other G h) - mass G S x := by
  obtain ⟨_,he,hm⟩ := edge_spec G h
  have hi : G.src (edge G h) = other G h ∨ G.dst (edge G h) = other G h :=
    by have := pair G h; tauto
  rw [erase_mass G he,ite_eq_left hi,hm]

theorem erase_remote (h : leaf G S x) {y : ℕ} (hx : y ≠ x) (hy : y ≠ other G h) :
    mass G (S.erase (edge G h)) y = mass G S y := by
  obtain ⟨_,he,_⟩ := edge_spec G h
  have hi : ¬ (G.src (edge G h) = y ∨ G.dst (edge G h) = y) := by have := pair G h; omega
  rw [erase_mass G he,ite_eq_right hi,Nat.sub_zero]

structure Cursor (m : ℕ) where
  S : Finset (Fin m)
  x : ℕ
  j : ℕ

def ends := List.ofFn G.src ++ List.ofFn G.dst

@[simp] theorem ends_length : (ends G).length = 2*m := by simp [ends,two_mul]

def start (m : ℕ) : Cursor m := ⟨Finset.univ,0,0⟩

def advance (s : Cursor m) : Cursor m :=
  if s.j < 2*m then ⟨s.S,(ends G).getD s.j 0,s.j+1⟩ else s

noncomputable def pop (s : Cursor m) (h : leaf G s.S s.x) : Cursor m :=
  ⟨s.S.erase (edge G h),other G h,s.j⟩

instance : Decidable (leaf G S x) := inferInstanceAs (Decidable (_ / _ = (1:ℕ)))

noncomputable def step (s : Cursor m) : Cursor m :=
  if h : leaf G s.S s.x then pop G s h else advance G s

noncomputable def run (i : ℕ) := (step G)^[i] (start m)

@[simp] theorem run_zero : run G 0 = start m := rfl

theorem run_succ (i : ℕ) : run G (i+1) = step G (run G i) := Function.iterate_succ_apply' _ _ _

structure Good (s : Cursor m) (i : ℕ) : Prop where
  legal : G.Forest s.S ↔ G.Forest Finset.univ
  index : s.j ≤ 2*m
  seen : ∀ v, leaf G s.S v → v = s.x ∨ ∃ u, s.j ≤ u ∧ u < 2*m ∧ (ends G).getD u 0 = v
  remaining : (∃ v, leaf G s.S v) → i+s.S.card+(2*m-s.j) ≤ 3*m

theorem initial : Good G (start m) 0 := by
  refine ⟨Iff.rfl,Nat.zero_le _,?_,by simp [start]; omega⟩
  intro v hv
  obtain ⟨e,he⟩ := unique G hv
  have hh := ((edge_mem G (start m).S v e).mp (by simp [he])).2
  have hi : v ∈ ends G := by
    simp only [ends,List.mem_append,List.mem_ofFn]
    exact hh.imp (fun h => ⟨e,h⟩) (fun h => ⟨e,h⟩)
  obtain ⟨i,hi,hv⟩ := List.getElem_of_mem hi
  exact Or.inr ⟨i,Nat.zero_le _,by simpa using hi,by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,hv]⟩

variable {G} {s : Cursor m} {i : ℕ}

theorem Good.pop (g : Good G s i) (hg : G.Loopless) (h : leaf G s.S s.x) :
    Good G (Peel.pop G s h) (i+1) := by
  obtain ⟨he,hm,_⟩ := edge_spec G h
  refine ⟨(remove G _ _ hg he).trans g.legal,g.index,?_,?_⟩
  · intro v hv
    by_cases hx : v = s.x
    · subst v
      simp [Peel.pop,leaf,erase_zero G h] at hv
    by_cases hy : v = other G h
    · exact Or.inl hy
    have hl : leaf G s.S v := by simpa [Peel.pop,leaf,erase_remote G h hx hy] using hv
    exact Or.inr ((g.seen v hl).resolve_left hx)
  · intro _
    have hp := g.remaining ⟨_,h⟩
    have hm' := Finset.card_pos.mpr ⟨_,hm⟩
    simp only [Peel.pop,Finset.card_erase_of_mem hm]
    omega

theorem Good.advance (g : Good G s i) (h : ¬ leaf G s.S s.x) :
    Good G (Peel.advance G s) (i+1) := by
  have later (v) (hv : leaf G s.S v) := (g.seen v hv).resolve_left (by
    rintro rfl; exact h hv)
  unfold Peel.advance
  split
  next hj =>
    refine ⟨g.legal,hj,?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,hv',he⟩ := later v hv
      rcases hu.eq_or_lt with rfl|hl
      · exact Or.inl he.symm
      exact Or.inr ⟨u,hl,hv',he⟩
    · intro hh
      have := g.remaining hh
      dsimp only
      omega
  next hj =>
    exact ⟨g.legal,g.index,g.seen,fun ⟨v,hv⟩ =>
      (let ⟨_,h₁,h₂,_⟩ := later v hv; (hj (h₁.trans_lt h₂)).elim)⟩

theorem good (hg : G.Loopless) (i : ℕ) : Good G (run G i) i := by
  induction i with
  | zero => exact initial G
  | succ i ih =>
    rw [run_succ,step]
    split
    · exact ih.pop hg ‹_›
    · exact ih.advance ‹_›

theorem verdict (hg : G.Loopless) :
    (run G (3*m)).S.card = 0 ↔ G.Forest Finset.univ := by
  have h := good hg (3*m)
  rw [←h.legal]
  constructor
  · intro he
    rw [Finset.card_eq_zero.mp he]
    simp [LGraph.Forest]
  intro hf
  by_contra hn
  have hp := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have := h.remaining (forest_leaf G _ hg hf hp)
  omega

end GraphicMI.Ram.Peel
