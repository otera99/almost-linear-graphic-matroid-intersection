module

public import GraphicMI.Centroid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Incidence and rerooting work over a complete hierarchy level

The same tree adjacency lists are used on every level. The regions
containing endpoints of tree edges are disjoint, and a singleton
outside that support never needs a center search. In particular the
bound has no hidden term for isolated vertices.

The units counted are traversal rounds and visits to entries of vertex,
incidence and parent-child lists, assuming indexed vertex tables.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts

namespace Search

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {U S : Finset V}
  (adj : V → List V) (inside : V → Bool)

def added (s : State V) : ℕ :=
  match s.todo with
  | [] => 0
  | (_, y) :: _ =>
    if inside y = true ∧ s.seen y = false then (adj y).length else 0

variable [DecidableEq V]

/-- Total number of additional pending pairs after the root's list. -/
def pushed : ℕ → State V → ℕ
  | 0, _ => 0
  | i + 1, s => added adj inside s + pushed i (step adj inside s)

private theorem step_size (s : State V) (hne : s.todo ≠ []) :
    (step adj inside s).todo.length + 1 = s.todo.length + added adj inside s := by
  unfold step added
  cases he : s.todo with
  | nil => exact (hne he).elim
  | cons e rest =>
    rcases e with ⟨x, y⟩
    dsimp only
    split <;> simp only [push, List.length_append, List.length_map, List.length_cons]
    omega

theorem pushed_bound (ha : Incidence G T adj) (hi : ∀ x, inside x = true ↔ x ∈ U)
    (fuel : ℕ) {s : State V} {r : V} (hv : Valid G T U r s S) :
    pushed adj inside fuel s + budget adj S ≤ budget adj U := by
  induction fuel generalizing s S with
  | zero =>
    rw [pushed, zero_add]
    exact budget_mono adj hv.found
  | succ i ih =>
    rw [pushed]
    by_cases he : s.todo = []
    · simpa only [added, step, he, zero_add] using ih hv
    obtain ⟨W, hw, hc⟩ := step_valid adj inside ha hi hv he
    have := step_size adj inside s he
    have := ih hw
    omega

/-- Two region passes (membership initialization and summing degrees),
two passes per incidence (computing lengths and processing pending arcs),
two list visits per pushed pair (map and append), then six per discovery
(length, collect, and two reverse/fold pairs). -/
def scans (U : Finset V) (r : V) : ℕ :=
  let fuel := budget adj U
  let s := init adj r
  2 * U.card + 2 * fuel + 2 * ((adj r).length + pushed adj inside fuel s) +
    6 * (run adj inside fuel s).pairs.length

theorem scans_bound (ha : Incidence G T adj) (hi : ∀ x, inside x = true ↔ x ∈ U)
    (hc : Connected G T U) {r : V} (hr : r ∈ U) :
    scans adj inside U r ≤ 8 * U.card + 4 * budget adj U := by
  have h := pushed_bound adj inside ha hi (budget adj U) (start_valid adj hr ha)
  have h₁ : budget adj {r} = (adj r).length := by simp [budget]
  rw [h₁] at h
  have h₂ := (order adj inside ha hi hc hr).length
  unfold scans
  dsimp only
  omega

end Search

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : LGraph V E} {T : Finset E} (P : TreeCuts G T)

def endpoints (G : LGraph V E) (T : Finset E) : Finset V :=
  T.image G.src ∪ T.image G.dst

noncomputable def regions (i : ℕ) : Finset (Finset V) :=
  (endpoints G T).image (P.hierarchy.block i)

theorem regions_disjoint (i : ℕ) :
    Set.PairwiseDisjoint (P.regions i : Set (Finset V)) id := by
  intro U hu W hw hne
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact hne ((P.hierarchy.block_eq i a x hx).symm.trans (P.hierarchy.block_eq i b x hx'))

theorem regions_union (i : ℕ) : (P.regions i).biUnion id = endpoints G T := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨U, hu, hx⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    by_cases h : x = y
    · exact h ▸ hy
    have hj : G.Joined T y x := P.mem_component.mp (P.hierarchy.block_subset
      (Nat.zero_le i) y hx)
    obtain ⟨e, he, he'⟩ := P.first_edge hj.symm h
    have ht := (P.mem_path.mp he).1
    exact Finset.mem_union.mpr (he'.imp (fun h => Finset.mem_image.mpr ⟨e, ht, h⟩)
      (fun h => Finset.mem_image.mpr ⟨e, ht, h⟩))
  · intro hx
    exact ⟨_, Finset.mem_image_of_mem _ hx, P.hierarchy.mem_block i x⟩

/-- The search performed by the actual center function on a region. The
empty fallback is irrelevant for every block of the hierarchy. -/
noncomputable def centerScans (G : LGraph V E) (T : Finset E) (U : Finset V) : ℕ :=
  match U.toList with
  | [] => 0
  | r :: _ => Search.scans (Search.build G T.toList) (fun v => decide (v ∈ U)) U r

omit [Fintype V] [DecidableEq E] in
theorem centerScans_bound (U : Finset V) (hu : P.Region U) :
    centerScans G T U ≤ 8 * U.card + 4 * Search.budget (Search.build G T.toList) U := by
  unfold centerScans
  cases he : U.toList with
  | nil => exact Nat.zero_le _
  | cons r _ =>
    exact Search.scans_bound _ _ (Search.build_correct G T) (by simp) (P.region_connected hu)
      (Finset.mem_toList.mp (by rw [he]; simp))

/-- Counting every distinct nonskipped block once, even on disconnected
forests. Empty support costs no center searches. -/
theorem level_scans (i : ℕ) :
    ∑ U ∈ P.regions i, centerScans G T U ≤ 24 * T.card := by
  let adj := Search.build G T.toList
  have hdis := P.regions_disjoint i
  have hs : (∑ U ∈ P.regions i, U.card) ≤ 2 * T.card := by
    rw [show (∑ U ∈ P.regions i, U.card) = ((P.regions i).biUnion id).card from
      (Finset.card_biUnion hdis).symm, P.regions_union, endpoints, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have ha : (∑ U ∈ P.regions i, Search.budget adj U) ≤ 2 * T.card := by
    have hsum : Search.budget adj ((P.regions i).biUnion id) =
        ∑ U ∈ P.regions i, Search.budget adj U := Finset.sum_biUnion hdis
    rw [P.regions_union] at hsum
    rw [← hsum]
    exact (Search.budget_mono adj (Finset.subset_univ _)).trans_eq
      ((Search.build_budget G T.toList).trans (by rw [Finset.length_toList]))
  refine (Finset.sum_le_sum (g := fun U => 8 * U.card + 4 * Search.budget adj U) ?_).trans ?_
  · intro U hU
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
    exact P.centerScans_bound _ (P.hierarchy.block_good i x)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    omega

theorem total_scans (d : ℕ) :
    ∑ i ∈ Finset.range d, ∑ U ∈ P.regions i, centerScans G T U ≤ d * (24 * T.card) := by
  simpa using Finset.sum_le_sum (s := Finset.range d) (fun i _ => P.level_scans i)

end GraphicMI.LGraph.TreeCuts
