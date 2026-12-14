module

public import GraphicMI.ScaledEuler
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Indexed implementation of the odd-arc traversal

This module takes vertex and arc numberings as data. It implements
adjacency stacks and orientation flags by vectors and proves a forward
simulation of the traversal in `ScaledEuler`. The iteration count is a
bound on abstract indexed operations. It is independent of any compiler's
choice of memory layout or reference counting strategy.
-/

@[expose] public section

namespace GraphicMI.MaxFlow.Euler.Indexed

variable {X Y V A : Type*} {n m : ℕ}

def indices (e : X ≃ Fin n) : List X := (List.finRange n).map e.symm

theorem mem_indices (e : X ≃ Fin n) (x : X) : x ∈ indices e :=
  List.mem_map.mpr ⟨e x, List.mem_finRange _, e.symm_apply_apply x⟩

theorem length_indices (e : X ≃ Fin n) : (indices e).length = n := by
  simp [indices]

def get (e : X ≃ Fin n) (u : Vector Y n) (x : X) : Y := u[(e x).val]

def put (e : X ≃ Fin n) (u : Vector Y n) (x : X) (y : Y) : Vector Y n := u.set (e x).val y

theorem get_put [DecidableEq X] (e : X ≃ Fin n) (u : Vector Y n) (x : X) (y : Y) :
    get e (put e u x y) = Function.update (get e u) x y := by
  funext z
  by_cases h : z = x
  · subst z
    simp [get, put]
  have hn : (e x).val ≠ (e z).val := fun eq => h (e.injective (Fin.ext eq)).symm
  rw [Function.update_of_ne h]
  exact Vector.getElem_set_ne _ _ hn

theorem get_tabulate (e : X ≃ Fin n) (f : X → Y) :
    get e (Vector.ofFn fun i => f (e.symm i)) = f := by
  funext x
  simp [get]

variable (ev : V ≃ Fin n) (ea : A ≃ Fin m) (tail head : A → V) (g : A → ℕ)

structure Tables (V A : Type*) (n m : ℕ) where
  starts : List V
  cursor : Option V
  adj : Vector (List (A × Bool)) n
  mark : Vector (Option Bool) m

def view (t : Tables V A n m) : State V A :=
  ⟨t.starts, t.cursor, get ev t.adj, get ea t.mark⟩

def prepend (adj : Vector (List (A × Bool)) n) (d : A × Bool) :
    Vector (List (A × Bool)) n :=
  let v := src tail head d
  put ev adj v (d :: get ev adj v)

def prepare (as : List A) : Vector (List (A × Bool)) n :=
  as.reverse.foldl (fun adj a =>
    if g a % 2 = 1 then prepend ev tail head (prepend ev tail head adj (a, false)) (a, true)
    else adj) (Vector.replicate n [])

def start : Tables V A n m :=
  ⟨indices ev, none, prepare ev tail head g (indices ea), Vector.replicate m none⟩

def advance (t : Tables V A n m) : Tables V A n m :=
  match t.starts with
  | [] => t
  | s :: rest =>
    let v := t.cursor.getD s
    match get ev t.adj v with
    | [] => ⟨rest, none, t.adj, t.mark⟩
    | d :: ds =>
      let adj := put ev t.adj v ds
      match get ea t.mark d.1 with
      | some _ => ⟨t.starts, t.cursor, adj, t.mark⟩
      | none => ⟨t.starts, some (dst tail head d), adj, put ea t.mark d.1 (some d.2)⟩

def run : ℕ → Tables V A n m → Tables V A n m
  | 0, t => t
  | i + 1, t => run i (advance ev ea tail head t)

def flags : Vector (Option Bool) m :=
  (run ev ea tail head (n + 2 * m) (start ev ea tail head g)).mark

variable [DecidableEq V]

private theorem prepend_eq (adj : Vector (List (A × Bool)) n) (d : A × Bool) :
    get ev (prepend ev tail head adj d) = push tail head (get ev adj) d := by
  simp only [prepend, push, get_put]

theorem prepare_eq (as : List A) :
    get ev (prepare ev tail head g as) = incidence tail head g as := by
  unfold prepare
  rw [List.foldl_reverse]
  induction as with
  | nil =>
    funext v
    simp [incidence, get]
  | cons a as ih =>
    rw [List.foldr_cons, incidence]
    split
    · rw [prepend_eq, prepend_eq, ih]
    · exact ih

theorem start_eq :
    view ev ea (start ev ea tail head g) = init tail head g (indices ev) (indices ea) := by
  have zero : get ea (Vector.replicate m (none : Option Bool)) = fun _ => none := by
    funext a
    simp [get]
  simp only [view, start, init, prepare_eq, zero]

variable [DecidableEq A]

theorem advance_eq (t : Tables V A n m) :
    view ev ea (advance ev ea tail head t) = step tail head (view ev ea t) := by
  unfold advance step view
  dsimp only
  cases hs : t.starts with
  | nil => simp only [hs]
  | cons s rest =>
    dsimp only
    cases get ev t.adj (t.cursor.getD s) with
    | nil => rfl
    | cons d ds =>
      dsimp only
      cases get ea t.mark d.1 <;> simp only [get_put]

theorem run_eq (i : ℕ) (t : Tables V A n m) :
    view ev ea (run ev ea tail head i t) = walk tail head i (view ev ea t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih => rw [run, walk, ih, advance_eq]

theorem flags_eq :
    get ea (flags ev ea tail head g) = orient tail head g (indices ev) (indices ea) := by
  have h := congrArg State.mark
    (run_eq ev ea tail head (n + 2 * m) (start ev ea tail head g))
  rw [start_eq] at h
  rw [orient, length_indices, length_indices]
  exact h

end GraphicMI.MaxFlow.Euler.Indexed
