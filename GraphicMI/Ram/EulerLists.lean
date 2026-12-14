module

public import GraphicMI.ScaledEulerSample
import Mathlib.Tactic.Linarith

/-!
# Singly-linked adjacency stacks for the odd-arc traversal

A pointer is one plus a zero-based dart index, or zero for the end.
Every arc has two slots, even when its endpoints coincide. Popping a
dart only changes the head at one vertex, leaving the next fields intact.
-/

@[expose] public section
namespace GraphicMI.Ram.Euler

open MaxFlow.Euler MaxFlow.Euler.Indexed

variable {V A X : Type*} {n m : ℕ}

def table (e : X ≃ Fin n) (f : X → ℕ) := List.ofFn (fun i => f (e.symm i))

@[simp] theorem table_length (e : X ≃ Fin n) (f : X → ℕ) : (table e f).length = n :=
  List.length_ofFn

@[simp] theorem table_get (e : X ≃ Fin n) (f : X → ℕ) (x : X) :
    (table e f)[(e x).val]'(by simp) = f x := by simp [table]

theorem table_set [DecidableEq X] (e : X ≃ Fin n) (f : X → ℕ) (x : X) (a : ℕ) :
    (table e f).set (e x).val a = table e (Function.update f x a) := by
  refine List.ext_getElem (by simp) fun i hi hj => ?_
  have h : i < n := by simpa using hj
  by_cases he : (e x).val = i
  · subst i; simp [table]
  · have hn : e.symm ⟨i,h⟩ ≠ x := by
      intro hu
      have ht := congrArg (fun t => (e t).val) hu
      exact he (by simpa using ht.symm)
    rw [List.getElem_set_ne he]
    simp [table,hn]

theorem table_const (e : X ≃ Fin n) (v : ℕ) :
    table e (fun _ => v) = List.replicate n v := by
  refine List.ext_getElem (by simp) fun i hi hj => ?_
  simp [table]

variable (ev : V ≃ Fin n) (ea : A ≃ Fin m)

def slot (d : A × Bool) := 2*(ea d.1).val + d.2.toNat

theorem slot_lt (d : A × Bool) : slot ea d < 2*m := by
  have h : d.2.toNat ≤ 1 := by cases d.2 <;> decide
  unfold slot; omega

theorem slot_inj : Function.Injective (slot ea) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  cases b <;> cases d <;> simp [slot] at he ⊢ <;>
    first | omega | exact ea.injective (Fin.ext (by omega))

def ptr : List (A × Bool) → ℕ
  | [] => 0
  | d :: _ => slot ea d + 1

theorem ptr_le (xs : List (A × Bool)) : ptr ea xs ≤ 2*m := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons d ds => exact slot_lt ea d

def heads (adj : V → List (A × Bool)) := table ev (fun v => ptr ea (adj v))

@[simp] theorem heads_length (adj : V → List (A × Bool)) :
    (heads ev ea adj).length = n := table_length _ _

@[simp] theorem heads_get (adj : V → List (A × Bool)) (v : V) :
    (heads ev ea adj)[(ev v).val]'(by simp) = ptr ea (adj v) := table_get _ _ _

theorem heads_set [DecidableEq V] (adj : V → List (A × Bool)) (v : V) (xs : List (A × Bool)) :
    (heads ev ea adj).set (ev v).val (ptr ea xs) = heads ev ea (Function.update adj v xs) := by
  unfold heads
  rw [table_set]
  congr 1
  funext x
  by_cases hx : x = v <;> simp [hx]

def Chain (links : List ℕ) : List (A × Bool) → Prop
  | [] => True
  | d :: ds => links[slot ea d]? = some (ptr ea ds) ∧ Chain links ds

theorem chain_write {links : List ℕ} {d : A × Bool} {ds : List (A × Bool)}
    (hs : Chain ea links ds) (hd : d ∉ ds) (x : ℕ) :
    Chain ea (links.set (slot ea d) x) ds := by
  induction ds with
  | nil => trivial
  | cons b bs ih =>
    have hn : slot ea d ≠ slot ea b := fun h => hd (List.mem_cons.mpr (.inl (slot_inj ea h)))
    exact ⟨by rw [List.getElem?_set_ne hn]; exact hs.1,ih hs.2 (fun h => hd (List.mem_cons_of_mem _ h))⟩

theorem chain_push {links : List ℕ} {adj : V → List (A × Bool)} (hl : links.length = 2*m)
    (hc : ∀ v, Chain ea links (adj v)) (d : A × Bool) (hd : ∀ v, d ∉ adj v)
    [DecidableEq V] (tail head : A → V) :
    ∀ v, Chain ea (links.set (slot ea d) (ptr ea (adj (src tail head d))))
      (push tail head adj d v) := by
  intro v
  let u := src tail head d
  have h := chain_write ea (hc v) (hd v) (ptr ea (adj u))
  by_cases he : v = u
  · subst v
    unfold push
    rw [Function.update_self]
    exact ⟨List.getElem?_set_self (hl.symm ▸ slot_lt ea d),h⟩
  · unfold push
    rw [Function.update_of_ne he]
    exact h

variable [DecidableEq V] (tail head : A → V) (g : A → ℕ) (scratch : List ℕ)

def links : List A → List ℕ
  | [] => scratch
  | a :: as =>
    let ys := links as
    let adj := incidence tail head g as
    if g a % 2 = 1 then
      (ys.set (slot ea (a,false)) (ptr ea (adj (tail a)))).set
        (slot ea (a,true)) (ptr ea (push tail head adj (a,false) (head a)))
    else ys

@[simp] theorem links_length (xs : List A) :
    (links ea tail head g scratch xs).length = scratch.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [links]; split <;> simp [ih]

theorem mem_push {adj : V → List (A × Bool)} {d b : A × Bool} {v : V}
    (h : d ∈ push tail head adj b v) : d = b ∨ d ∈ adj v := by
  unfold push at h
  by_cases he : v = src tail head b
  · subst v
    rw [Function.update_self] at h
    exact List.mem_cons.mp h
  · exact .inr (by rwa [Function.update_of_ne he] at h)

theorem mem_incidence {d : A × Bool} {v : V} {xs : List A}
    (h : d ∈ incidence tail head g xs v) : d.1 ∈ xs := by
  induction xs with
  | nil => simp [incidence] at h
  | cons a as ih =>
    rw [incidence] at h
    split at h
    · rcases mem_push tail head h with rfl | h'
      · exact List.mem_cons_self
      rcases mem_push tail head h' with rfl | h''
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih h'')
    · exact List.mem_cons_of_mem _ (ih h)

theorem chain_links (hs : scratch.length = 2*m) {xs : List A} (hn : xs.Nodup) :
    ∀ v, Chain ea (links ea tail head g scratch xs) (incidence tail head g xs v) := by
  induction xs with
  | nil => exact fun _ => trivial
  | cons a as ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hn
    have hl : (links ea tail head g scratch as).length = 2*m := by simp [hs]
    have hf (v) (b : Bool) : (a,b) ∉ incidence tail head g as v :=
      fun h => ha (mem_incidence tail head g h)
    rw [links,incidence]
    split
    · have h1 := chain_push ea hl (ih hnd) (a,false) (fun v => hf v _) tail head
      exact chain_push ea (by rwa [List.length_set]) h1 (a,true) (fun v h =>
        (mem_push tail head h).elim (by simp) (hf v _)) tail head
    · exact ih hnd

end GraphicMI.Ram.Euler
