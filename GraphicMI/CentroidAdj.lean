module

public import GraphicMI.CentroidWalk
public import Mathlib.Data.Finset.Dedup

/-! One adjacency-table construction suffices for all levels of the
centroid decomposition. Each edge contributes two incidence records. -/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search

variable {V E : Type*} [DecidableEq V]

def prepend (adj : V → List V) (x y : V) : V → List V :=
  Function.update adj x (y :: adj x)

def build (G : LGraph V E) (es : List E) : V → List V :=
  es.reverse.foldl (fun adj e => prepend (prepend adj (G.src e) (G.dst e))
    (G.dst e) (G.src e)) (fun _ => [])

private theorem prepend_mem (adj : V → List V) (x y a b : V) :
    b ∈ prepend adj x y a ↔ (x = a ∧ y = b) ∨ b ∈ adj a := by
  by_cases h : a = x
  · subst a
    simp [prepend, eq_comm]
  · simp [prepend, h, Ne.symm h]

theorem build_mem (G : LGraph V E) (es : List E) (a b : V) :
    b ∈ build G es a ↔
      ∃ e ∈ es, (G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a) := by
  unfold build
  rw [List.foldl_reverse]
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, prepend_mem, prepend_mem, ih]
    simp only [List.mem_cons]
    grind

theorem build_correct (G : LGraph V E) (T : Finset E) : Incidence G T (build G T.toList) := by
  intro a b
  simp only [build_mem, Finset.mem_toList, Adjacent]

variable [Fintype V]

private theorem prepend_budget (adj : V → List V) (x y : V) :
    budget (prepend adj x y) Finset.univ = budget adj Finset.univ + 1 := by
  have h (a : V) :
      (prepend adj x y a).length = (adj a).length + if x = a then 1 else 0 := by
    by_cases he : a = x
    · simp [prepend, he]
    · simp [prepend, he, Ne.symm he]
  simp only [budget, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem build_budget (G : LGraph V E) (es : List E) :
    budget (build G es) Finset.univ = 2 * es.length := by
  unfold build
  rw [List.foldl_reverse]
  induction es with
  | nil => simp [budget]
  | cons e es ih =>
    rw [List.foldr_cons, prepend_budget, prepend_budget, ih, List.length_cons]
    omega

end GraphicMI.LGraph.TreeCuts.Search
