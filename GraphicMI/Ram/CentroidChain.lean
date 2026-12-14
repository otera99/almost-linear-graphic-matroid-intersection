module

public import GraphicMI.Ram.CentroidNext

/-!
# Linked incidence lists as the DFS frontier

Every visited vertex carries one extra pointer. When a new vertex is
discovered, its pointer remembers where to resume the old frontier once
its own incidences have been scanned. Original links remain read-only.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs

open LGraph TreeCuts Search Median

structure Darts (n m k : ℕ) where
  first : Fin n → ℕ
  src : Fin k → Fin n
  dst : Fin k → Fin n
  label : Fin k → ℕ
  next : Fin k → ℕ

variable {n m k : ℕ} (D : Darts n m k)

inductive Neighbors (x : Fin n) : ℕ → List (Fin n) → Prop where
  | nil : Neighbors x 0 []
  | cons (j : Fin k) {l} : D.src j = x → Neighbors x (D.next j) l →
      Neighbors x (j.val+1) (D.dst j :: l)

structure Represents (adj : Fin n → List (Fin n)) (inc : Columns.Inc n m) : Prop where
  neighbors : ∀ x, Neighbors D x (D.first x) (adj x)
  labels : ∀ j, D.label j = branchId m (Indexed.edgeTo inc (D.dst j) (D.src j))

def resume (a : Counts n) (j : Fin k) :=
  if D.next j = 0 then a (D.src j) else D.next j

def head (x : Fin n) (rest : ℕ) := if D.first x = 0 then rest else D.first x

inductive Chain (a : Counts n) : ℕ → Pairs n → Prop where
  | nil : Chain a 0 []
  | cons (j : Fin k) {l} : Chain a (resume D a j) l →
      Chain a (j.val+1) ((D.src j,D.dst j)::l)

variable {D} {x : Fin n} {a : Counts n} {q c : ℕ} {t : Pairs n}

theorem Chain.change (h : Chain D a q t) (v : ℕ)
    (hx : ∀ u y, (u,y) ∈ t → u ≠ x) : Chain D (Function.update a x v) q t := by
  induction h with
  | nil => exact .nil
  | cons j _ ih =>
    have hn := hx _ _ (List.mem_cons_self ..)
    apply Chain.cons
    rw [resume,Function.update_of_ne hn]
    exact ih (fun _ _ hm => hx _ _ (List.mem_cons_of_mem _ hm))

theorem Neighbors.attach {l : List (Fin n)} (h : Neighbors D x c l)
    (ha : a x = q) (ht : Chain D a q t) :
    Chain D a (if c = 0 then q else c) ((l.map fun y => (x,y)) ++ t) := by
  induction h with
  | nil => simpa using ht
  | cons j he _ ih =>
    subst x
    simp only [List.map_cons,List.cons_append,Nat.succ_ne_zero,↓reduceIte]
    apply Chain.cons
    rwa [resume,ha]

theorem Chain.prepend {adj : Fin n → List (Fin n)} {inc : Columns.Inc n m}
    (h : Chain D a q t) (hr : Represents D adj inc)
    (hx : ∀ u y, (u,y) ∈ t → u ≠ x) :
    Chain D (Function.update a x q) (head D x q) (push adj x t) :=
  (hr.neighbors x).attach (Function.update_self ..) (h.change _ hx)

theorem Chain.read {u y : Fin n} (h : Chain D a q ((u,y)::t)) :
    ∃ j : Fin k, q = j.val+1 ∧ D.src j = u ∧ D.dst j = y ∧
      Chain D a (resume D a j) t := by
  cases h with | cons j h => exact ⟨j,rfl,rfl,rfl,h⟩

variable {E : Type*} {G : LGraph (Fin n) E} {T : Finset E}
  {U S : Finset (Fin n)} {s : State (Fin n)} {r : Fin n}
  {adj : Fin n → List (Fin n)} {inc : Columns.Inc n m}
  {inside : Fin n → Bool}

structure Snap (n : ℕ) where
  state : State (Fin n)
  top : ℕ
  stack : Counts n

def start (D : Darts n m k) (adj : Fin n → List (Fin n)) (r : Fin n) (a : Counts n) :
    Snap n :=
  ⟨init adj r,D.first r,Function.update a r 0⟩

def fresh (inside : Fin n → Bool) (s : State (Fin n)) (y : Fin n) :=
  inside y = true ∧ s.seen y = false

instance (inside : Fin n → Bool) (s : State (Fin n)) (y : Fin n) :
    Decidable (fresh inside s y) := inferInstanceAs (Decidable (_ ∧ _))

def move (D : Darts n m k) (adj : Fin n → List (Fin n)) (inside : Fin n → Bool) (z : Snap n) :
    Snap n :=
  let u := step adj inside z.state
  if h : z.top-1 < k then
    let j := (⟨z.top-1,h⟩ : Fin k)
    let q := resume D z.stack j
    if fresh inside z.state (D.dst j) then
      ⟨u,head D (D.dst j) q,Function.update z.stack (D.dst j) q⟩
    else ⟨u,q,z.stack⟩
  else ⟨u,0,z.stack⟩

def walk (D : Darts n m k) (adj : Fin n → List (Fin n)) (inside : Fin n → Bool)
    (r : Fin n) (a : Counts n) : ℕ → Snap n
  | 0 => start D adj r a
  | t+1 => move D adj inside (walk D adj inside r a t)

theorem walk_state (D : Darts n m k) (adj : Fin n → List (Fin n)) (inside : Fin n → Bool)
    (r : Fin n) (a : Counts n) (i : ℕ) :
    (walk D adj inside r a i).state = run adj inside i (init adj r) := by
  have step_last (s : State (Fin n)) (j : ℕ) :
      run adj inside (j+1) s = step adj inside (run adj inside j s) := by
    induction j generalizing s with
    | zero => rfl
    | succ j ih => exact ih _
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,step_last,← ih]
    unfold move
    dsimp only
    split_ifs <;> rfl

structure Sound (G : LGraph (Fin n) E) (T : Finset E) (U : Finset (Fin n))
    (r : Fin n) (D : Darts n m k) (adj : Fin n → List (Fin n)) (i : ℕ) (z : Snap n) : Prop where
  chain : Chain D z.stack z.top z.state.todo
  valid : ∃ S : Finset (Fin n), Search.Valid G T U r z.state S ∧
    z.state.todo.length + i = budget adj S

theorem initial (ha : Incidence G T adj) (hr : r ∈ U) (hd : Represents D adj inc)
    (a : Counts n) : Sound G T U r D adj 0 (start D adj r a) := by
  refine ⟨?_,{r},start_valid adj hr ha,?_⟩
  · have h := (Chain.nil (D := D) (a := a)).prepend (x := r) hd (by simp)
    by_cases hh : D.first r = 0 <;> simpa [start,init,head,hh] using h
  · simp [start,init,push,budget]

variable {i : ℕ} {z : Snap n}

theorem Sound.nonempty (h : Sound G T U r D adj i z) (hc : Connected G T U)
    (hi : i < budget adj U) : z.state.todo ≠ [] := by
  rintro he
  obtain ⟨S,hv,hb⟩ := h.valid
  have hs := hc S hv.found ⟨r,hv.order.root⟩ (fun x hx y hy ha =>
    by_contra fun hn => List.not_mem_nil (he ▸ hv.frontier x hx y hy ha hn))
  rw [he,List.length_nil,zero_add,hs] at hb
  exact hi.ne hb

theorem Sound.fetch (h : Sound G T U r D adj i z) (hc : Connected G T U)
    (hi : i < budget adj U) :
    ∃ (j : Fin k) (l : Pairs n), z.top = j.val+1 ∧
      z.state.todo = (D.src j,D.dst j)::l ∧ Chain D z.stack (resume D z.stack j) l := by
  cases he : z.state.todo with
  | nil => exact (h.nonempty hc hi he).elim
  | cons e l =>
    obtain ⟨x,y⟩ := e
    obtain ⟨j,hj,rfl,rfl,ht⟩ := Chain.read (he ▸ h.chain)
    exact ⟨j,l,hj,rfl,ht⟩

theorem advance (inside : Fin n → Bool) (adj : Fin n → List (Fin n)) {j : Fin k} {l : Pairs n}
    (hq : z.top = j.val+1) (ht : z.state.todo = (D.src j,D.dst j)::l) :
    move D adj inside z =
    if fresh inside z.state (D.dst j) then
      ⟨⟨Function.update z.state.seen (D.dst j) true,push adj (D.dst j) l,
          (D.src j,D.dst j)::z.state.pairs⟩,
       head D (D.dst j) (resume D z.stack j),
       Function.update z.stack (D.dst j) (resume D z.stack j)⟩
    else ⟨⟨z.state.seen,l,z.state.pairs⟩,resume D z.stack j,z.stack⟩ := by
  by_cases hf : fresh inside z.state (D.dst j) <;>
    simp [move,hq,step,ht,j.isLt,hf,show (inside (D.dst j) = true ∧ z.state.seen (D.dst j) = false)
      ↔ fresh inside z.state (D.dst j) from Iff.rfl]

theorem Sound.more (h : Sound G T U r D adj i z)
    (ha : Incidence G T adj) (hd : Represents D adj inc)
    (hi : ∀ x, inside x = true ↔ x ∈ U) (hc : Connected G T U)
    (hb : i < budget adj U) : Sound G T U r D adj (i+1) (move D adj inside z) := by
  obtain ⟨S,hv,hs⟩ := h.valid
  obtain ⟨j,l,hq,ht,hchain⟩ := h.fetch hc hb
  constructor
  · rw [advance inside adj hq ht]
    split
    next hf =>
      apply Chain.prepend hchain hd
      intro x y hx he
      have hx' := (hv.incidence x y (by rw [ht]; exact List.mem_cons_of_mem _ hx)).1
      rw [he,← hv.seen,hf.2] at hx'
      contradiction
    next => exact hchain
  · obtain ⟨W,hw,he⟩ := step_valid adj inside ha hi hv (h.nonempty hc hb)
    have hm : (move D adj inside z).state = step adj inside z.state := by
      unfold move
      dsimp only
      split_ifs <;> rfl
    exact ⟨W,hm ▸ hw,by rw [hm]; omega⟩

theorem sound (ha : Incidence G T adj) (hr : r ∈ U) (hd : Represents D adj inc)
    (hi : ∀ x, inside x = true ↔ x ∈ U) (hc : Connected G T U) (a : Counts n)
    (hb : i ≤ budget adj U) : Sound G T U r D adj i (walk D adj inside r a i) := by
  induction i with
  | zero => exact initial ha hr hd a
  | succ i ih => exact (ih (by omega)).more ha hd hi hc hb

theorem Sound.room (h : Sound G T U r D adj i z)
    {y : Fin n} (hy : y ∈ U) (hf : z.state.seen y = false) :
    z.state.pairs.length + 1 < U.card := by
  obtain ⟨S,hv,_⟩ := h.valid
  rw [hv.order.length]
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hv.found |>.mpr
    ⟨y,hy,fun hm => Bool.false_ne_true (hf.symm.trans ((hv.seen _).mpr hm))⟩)

end GraphicMI.Ram.CentroidRoots.Dfs
