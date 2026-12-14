module

public import GraphicMI.CentroidCost

/-!
# Free choice of the centroid traversal order

A selector can be fixed separately for every spanning forest. All
neighbour orders are allowed, and any vertex of each nonempty region can
be the local traversal seed. The seed must be a function of the region,
so the vertices of a single region agree on the chosen center.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts

open Search Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E}

/-- A choice of representation. Incidence is a membership condition and
does not select any particular ordering. -/
structure Selector (G : LGraph V E) (T : Finset E) where
  adj : V → List V
  incidence : Incidence G T adj
  seed : Finset V → V → V
  mem : ∀ U : Finset V, U.Nonempty → ∀ x, seed U x ∈ U
  same : ∀ U : Finset V, U.Nonempty → ∀ x y, seed U x = seed U y

namespace Selector

variable [DecidableEq V] (s : Selector G T) (P : TreeCuts G T)

/-- In particular we may enumerate the tree edges in any order, and
take the first vertex in the local enumeration of each region. -/
def byLists (es : List E) (he : ∀ e, e ∈ es ↔ e ∈ T) (vertices : Finset V → List V)
    (hv : ∀ U x, x ∈ vertices U ↔ x ∈ U) : Selector G T where
  adj := build G es
  incidence x y := by simp only [build_mem, he, Adjacent]
  seed U x := (vertices U).headD x
  mem U hn x := by
    rw [← hv]
    cases hs : vertices U with
    | nil =>
      obtain ⟨v,hv'⟩ := hn
      exact (List.not_mem_nil (hs ▸ (hv U v).mpr hv')).elim
    | cons => exact List.mem_cons_self ..
  same U hn x y := by
    cases hs : vertices U with
    | nil =>
      obtain ⟨v,hv'⟩ := hn
      exact (List.not_mem_nil (hs ▸ (hv U v).mpr hv')).elim
    | cons => rfl

def pick (U : Finset V) (x : V) : V :=
  center s.adj (fun v => decide (v ∈ U)) (s.seed U x) (budget s.adj U)

variable {U : Finset V}

theorem pick_eq (hn : U.Nonempty) (x y : V) : s.pick U x = s.pick U y := by
  rw [pick, pick, s.same U hn x y]

theorem pick_spec (hu : P.Region U) (hn : U.Nonempty) (x : V) :
    s.pick U x ∈ U ∧ ∀ v ∈ U, P.weight U (s.pick U x) ≤ P.weight U v :=
  center_spec _ _ P s.incidence (by simp) (P.region_connected hu) (s.mem U hn x)

theorem indexed {m : ℕ} {slot : V → Option (Fin m)} (hs : Numbering slot U)
    (hu : P.Region U) (hn : U.Nonempty) (x : V) :
    runCenter slot s.adj (s.seed U x) (budget s.adj U) = s.pick U x := by
  have hi : (fun v => (slot v).isSome) = (fun v => decide (v ∈ U)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [hs.mem]
  rw [runCenter_eq slot _ hs s.incidence (P.region_connected hu) (s.mem U hn _), hi]
  rfl

variable [Fintype V] [DecidableEq E]

noncomputable def hierarchy : Hierarchy V (Option E) where
  start := P.component
  point := P.hierarchy.point
  same := P.hierarchy.same
  Good := P.Region
  good := P.component_region
  center := s.pick
  branch := P.branch
  center_mem _ hu hn x := (s.pick_spec P hu hn x).1
  center_eq _ _ hn := s.pick_eq hn
  child_good _ hu x hx := P.region_filter hu (s.pick_spec P hu ⟨x,hx⟩ x).1 x
  child_half _ hu x hx hsize := by
    obtain ⟨hc, hmin⟩ := s.pick_spec P hu ⟨x,hx⟩ x
    exact P.half_of_weight_min hu hx hsize hc hmin

theorem root_joined (i : ℕ) (x : V) : G.Joined T x ((s.hierarchy P).root i x) :=
  Region.joined (P := P) ((s.hierarchy P).block_good i x)
    ((s.hierarchy P).mem_block i x) ((s.hierarchy P).root_mem i x)

/-- Correctness of both indexed traversals for this selector. The
local numbering can be chosen independently in every block. -/
theorem discover (i : ℕ) (x : V) {b : Block V}
    (hs : Numbering b.localId ((s.hierarchy P).block i x))
    (hd : b.seed = s.seed ((s.hierarchy P).block i x) x)
    (hf : b.fuel = budget s.adj ((s.hierarchy P).block i x)) :
    (discovery s.adj b).1 = (s.hierarchy P).root i x ∧
      Order G T ((s.hierarchy P).root i x) ((s.hierarchy P).block i x)
        (discovery s.adj b).2 := by
  let H := s.hierarchy P
  have hr : runCenter b.localId s.adj b.seed b.fuel = H.root i x := by
    rw [hd,hf]
    exact s.indexed P hs (H.block_good i x) (H.block_nonempty i x) x
  refine ⟨hr, ?_⟩
  unfold discovery
  dsimp only
  rw [hr, hf]
  have hw := congrArg Search.State.pairs
    (walk_eq b.localId s.adj hs (budget s.adj (H.block i x)) (Indexed.start b.localId s.adj (H.root i x)))
  rw [start_eq _ _ hs (H.root_mem i x)] at hw
  unfold view at hw
  dsimp only at hw
  rw [hw]
  exact order s.adj _ s.incidence hs.mem (P.region_connected (H.block_good i x)) (H.root_mem i x)

end Selector

end GraphicMI.LGraph.TreeCuts
