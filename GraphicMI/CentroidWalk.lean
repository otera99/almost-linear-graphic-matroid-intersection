module

public import GraphicMI.CentroidOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Traversal order for rerooting

A discovery pushes the new vertex's incidence list and adds one
parent-child pair to the reversed order. The traversal starts with
the root already marked. Its budget is the sum of adjacency lengths
of the region, including incidences to vertices outside the region.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {U : Finset V}
  (adj : V → List V) (inside : V → Bool)

/-- The same adjacency input can be reused on every region. -/
def Incidence (G : LGraph V E) (T : Finset E) (adj : V → List V) : Prop :=
  ∀ x y, y ∈ adj x ↔ G.Adjacent T x y

def Connected (G : LGraph V E) (T : Finset E) (U : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ U → S.Nonempty →
    (∀ x ∈ S, ∀ y ∈ U, G.Adjacent T x y → y ∈ S) → S = U

def budget (U : Finset V) : ℕ := ∑ v ∈ U, (adj v).length

structure State (V : Type*) where
  seen : V → Bool
  todo : List (V × V)
  pairs : List (V × V)

def push (x : V) (todo : List (V × V)) : List (V × V) :=
  (adj x).map (fun y => (x,y)) ++ todo

variable [DecidableEq V]

def init (r : V) : State V := ⟨fun x => decide (x = r), push adj r [], []⟩

def step (s : State V) : State V :=
  match s.todo with
  | [] => s
  | (x,y) :: rest =>
    if inside y = true ∧ s.seen y = false then
      ⟨Function.update s.seen y true, push adj y rest, (x,y) :: s.pairs⟩
    else ⟨s.seen, rest, s.pairs⟩

def run : ℕ → State V → State V
  | 0, s => s
  | n + 1, s => run n (step adj inside s)

def center (r : V) (fuel : ℕ) : V :=
  selectMedian r (run adj inside fuel (init adj r)).pairs

structure Valid (G : LGraph V E) (T : Finset E) (U : Finset V)
    (r : V) (s : State V) (S : Finset V) : Prop where
  found : S ⊆ U
  order : Order G T r S s.pairs
  seen : ∀ v, s.seen v = true ↔ v ∈ S
  incidence : ∀ x y, (x,y) ∈ s.todo → x ∈ S ∧ G.Adjacent T x y
  frontier : ∀ x ∈ S, ∀ y ∈ U, G.Adjacent T x y → y ∉ S → (x,y) ∈ s.todo

variable {r : V} {s : State V} {S : Finset V}

omit [DecidableEq V] in
theorem mem_push {x y z : V} {l : List (V × V)} :
    (x,y) ∈ push adj z l ↔ (z = x ∧ y ∈ adj z) ∨ (x,y) ∈ l := by
  simp [push, and_left_comm]

theorem start_valid (hr : r ∈ U) (ha : Incidence G T adj) :
    Valid G T U r (init adj r) {r} where
  found := Finset.singleton_subset_iff.mpr hr
  order := .initial
  seen x := by simp [init]
  incidence x y h := by
    have he := (mem_push adj).mp h
    rcases he with ⟨rfl, hy⟩ | hf
    · exact ⟨Finset.mem_singleton_self _, (ha _ _).mp hy⟩
    · exact (List.not_mem_nil hf).elim
  frontier x hx y _ hl _ := by
    rw [Finset.mem_singleton] at hx
    subst x
    exact (mem_push adj).mpr (.inl ⟨rfl, (ha _ _).mpr hl⟩)

omit [DecidableEq V] in
theorem budget_mono (h : S ⊆ U) : budget adj S ≤ budget adj U :=
  Finset.sum_le_sum_of_subset h

theorem step_valid (ha : Incidence G T adj) (hi : ∀ x, inside x = true ↔ x ∈ U)
    (hv : Valid G T U r s S) (hne : s.todo ≠ []) :
    ∃ W, Valid G T U r (step adj inside s) W ∧
      (step adj inside s).todo.length + budget adj S + 1 = s.todo.length + budget adj W := by
  cases h : s.todo with
  | nil => exact (hne h).elim
  | cons xy rest =>
    rcases xy with ⟨x,y⟩
    obtain ⟨hx, hl⟩ := hv.incidence x y (by rw [h]; simp)
    have tail (a b : V) (hab : (a,b) ∈ rest) : a ∈ S ∧ G.Adjacent T a b :=
      hv.incidence _ _ (by rw [h]; exact List.mem_cons_of_mem _ hab)
    have front (a : V) (ha' : a ∈ S) (b : V) (hb : b ∈ U) (hl' : G.Adjacent T a b)
        (hn : b ∉ S) (hby : b ≠ y) : (a,b) ∈ rest := by
      have hh := hv.frontier a ha' b hb hl' hn
      rw [h, List.mem_cons] at hh
      exact hh.resolve_left (fun eq => hby (congrArg Prod.snd eq))
    unfold step
    rw [h]
    dsimp only
    split
    next hnew =>
      have hy : y ∈ U := (hi _).mp hnew.1
      have hny : y ∉ S := by rw [← hv.seen, hnew.2]; decide
      refine ⟨insert y S, ⟨Finset.insert_subset hy hv.found, .attach hv.order hx hny hl,
        ?_, ?_, ?_⟩, ?_⟩
      · intro v
        by_cases he : v = y
        · simp [he]
        simp [hv.seen, he]
      · intro a b hab
        rcases (mem_push adj).mp hab with ⟨he, hb⟩ | hh
        · subst a
          exact ⟨Finset.mem_insert_self _ _, (ha _ _).mp hb⟩
        · exact ⟨Finset.mem_insert_of_mem (tail a b hh).1, (tail a b hh).2⟩
      · intro a ha' b hb hl' hn
        apply (mem_push adj).mpr
        rcases Finset.mem_insert.mp ha' with rfl | hm
        · exact .inl ⟨rfl, (ha _ _).mpr hl'⟩
        · rw [Finset.mem_insert, not_or] at hn
          exact .inr (front a hm b hb hl' hn.2 hn.1)
      · simp only [push, List.length_append, List.length_map, List.length_cons,
          budget, Finset.sum_insert hny]
        omega
    next hold =>
      refine ⟨S, ⟨hv.found, hv.order, hv.seen, tail, ?_⟩, by simp only [List.length_cons]; omega⟩
      intro a ha' b hb hl' hn
      refine front a ha' b hb hl' hn ?_
      intro eq
      subst b
      exact hold ⟨(hi _).mpr hb, Bool.eq_false_iff.mpr (fun ht => hn ((hv.seen _).mp ht))⟩

theorem complete (ha : Incidence G T adj) (hi : ∀ x, inside x = true ↔ x ∈ U)
    (hc : Connected G T U) (fuel : ℕ) (hv : Valid G T U r s S)
    (hb : s.todo.length + budget adj U ≤ fuel + budget adj S) :
    Order G T r U (run adj inside fuel s).pairs := by
  induction fuel generalizing s S with
  | zero =>
    have h := budget_mono adj hv.found
    have hn : s.todo = [] := List.length_eq_zero_iff.mp (by omega)
    have eq := hc S hv.found ⟨r, hv.order.root⟩ (fun a ha' b hb' hl =>
      by_contra fun hm => List.not_mem_nil (hn ▸ hv.frontier a ha' b hb' hl hm))
    subst S
    exact hv.order
  | succ n ih =>
    rw [run]
    by_cases hn : s.todo = []
    · have eq := hc S hv.found ⟨r, hv.order.root⟩ (fun a ha' b hb' hl =>
        by_contra fun hm => List.not_mem_nil (hn ▸ hv.frontier a ha' b hb' hl hm))
      subst S
      rw [show step adj inside s = s by simp [step, hn]]
      exact ih hv (by simp [hn])
    obtain ⟨W, hw, hc⟩ := step_valid adj inside ha hi hv hn
    exact ih hw (by omega)

theorem order (ha : Incidence G T adj) (hi : ∀ x, inside x = true ↔ x ∈ U)
    (hc : Connected G T U) (hr : r ∈ U) :
    Order G T r U (run adj inside (budget adj U) (init adj r)).pairs := by
  apply complete adj inside ha hi hc _ (start_valid adj hr ha)
  simp [init, push, budget, Nat.add_comm]

theorem center_spec (P : TreeCuts G T) (ha : Incidence G T adj)
    (hi : ∀ x, inside x = true ↔ x ∈ U) (hc : Connected G T U) (hr : r ∈ U) :
    let c := center adj inside r (budget adj U)
    c ∈ U ∧ ∀ v ∈ U, (∑ x ∈ U, P.dist c x) ≤ ∑ x ∈ U, P.dist v x :=
  P.selectMedian_spec (order adj inside ha hi hc hr)

end GraphicMI.LGraph.TreeCuts.Search
