module

public import GraphicMI.CentroidInputs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Total indexed construction work, including high-degree vertices

The units are list iterations, pending-pair pops, local array positions
initialized and input-level tests. Each unit uses a bounded number of
table operations. Numberings and the grouping of the current level
into regions are supplied to the vector program. This account excludes
building those dictionaries and translating abstract IDs to machine
addresses.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {N : ℕ}
  (inc : V → List (V × E)) (adj : V → List V)

/-- Each gate searches the child's own list. Scanning the parent's list
instead would already be quadratic on a star. -/
def labelScans (es : List (V × V)) : ℕ :=
  (es.map fun p => (inc p.2).length).sum

theorem labelScans_bound [DecidableEq V] (he : ∀ x, (inc x).map Prod.fst = adj x)
    {U : Finset V} {r : V} {es : List (V × V)} (h : Order G T r U es) :
    labelScans inc es + (adj r).length = budget adj U := by
  induction h with
  | initial => simp [labelScans, budget]
  | @attach W l x y _ _ hy _ ih =>
    have hd : (inc y).length = (adj y).length := by rw [← he, List.length_map]
    rw [budget, Finset.sum_insert hy]
    change (inc y).length + labelScans inc l + _ = (adj y).length + budget adj W
    rw [hd, Nat.add_assoc, ih]

variable [DecidableEq V]

def pairScans (b : Block V) (r : V) :=
  (adj r).length + pushed adj (fun v => (b.localId v).isSome) b.fuel (init adj r)

/-- Twelve scans of the vertices cover three temporary buffers for
rerooting, the second visited buffer, the six discovery passes and the
reverse/fold for records. Each incidence can contribute to the initial
degree sum and both traversal budgets. Every pending pair involves a
map and an append. Label lookups are charged separately. -/
def blockWork (b : Block V) :=
  let d := discovery adj b
  12 * b.n + 3 * b.fuel + 2 * pairScans adj b b.seed + 2 * pairScans adj b d.1 +
    labelScans inc d.2

private theorem pairScans_bound {U : Finset V} {b : Block V}
    (ha : Incidence G T adj) (hb : Ready adj U b) {x : V} (hx : x ∈ U) :
    pairScans adj b x ≤ budget adj U := by
  have hp := pushed_bound adj _ ha hb.indices.mem b.fuel (start_valid adj hx ha)
  have hs : budget adj {x} = (adj x).length := by simp [budget]
  rw [hs, Nat.add_comm] at hp
  exact hp

variable [Fintype V] [DecidableEq E] (P : TreeCuts G T)

theorem blockWork_bound (he : ∀ x, (inc x).map Prod.fst = build G T.toList x)
    (i : ℕ) (x : V) {b : Block V} (hb : Ready (build G T.toList) (P.hierarchy.block i x) b) :
    blockWork inc (build G T.toList) b ≤
      12 * (P.hierarchy.block i x).card + 8 * budget (build G T.toList) (P.hierarchy.block i x) := by
  have hseed : b.seed ∈ P.hierarchy.block i x := by
    rw [← hb.start x]
    rw [← Finset.mem_toList (s := P.hierarchy.block i x)]
    cases h : (P.hierarchy.block i x).toList with
    | nil => exact (List.not_mem_nil (h ▸ Finset.mem_toList.mpr (P.hierarchy.mem_block i x))).elim
    | cons => simp
  obtain ⟨hr, ho⟩ := discovery_spec P i x hb
  have h₁ := pairScans_bound _ (build_correct G T) hb hseed
  have h₂ := pairScans_bound _ (build_correct G T) hb (P.hierarchy.root_mem i x)
  have hl := labelScans_bound inc _ he ho
  unfold blockWork
  dsimp only
  rw [hb.size, hb.fuel, hr]
  omega

private theorem map_filterMap_sum {X Y : Type*} (l : List X) (f : X → Option Y) (g : Y → ℕ) :
    ((l.filterMap f).map g).sum = (l.map (fun x => ((f x).map g).getD 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases ha : f a <;> simp [ha, ih]

/-- Initialize the level vector and reserve one scan of the active
vertices for each of the parent, exit and branch columns. -/
noncomputable def levelWork (i : ℕ) :=
  4 * (endpoints G T).card +
    ((descriptors P i).map (blockWork inc (build G T.toList))).sum

theorem levelWork_bound (he : ∀ x, (inc x).map Prod.fst = build G T.toList x) (i : ℕ) :
    levelWork inc P i ≤ 48 * T.card := by
  let a := build G T.toList
  let f := fun U => ((describe a U).map (blockWork inc a)).getD 0
  have hsum : (∑ U ∈ P.regions i, f U) ≤
      ∑ U ∈ P.regions i, (12 * U.card + 8 * budget a U) := by
    apply Finset.sum_le_sum
    intro U hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, heq, hb⟩ := describe_ready a (P.hierarchy.block_nonempty i x)
    unfold f
    rw [heq]
    exact blockWork_bound inc P he i x hb
  have hdis := P.regions_disjoint i
  have hs : (∑ U ∈ P.regions i, U.card) = (endpoints G T).card :=
    (Finset.card_biUnion hdis).symm.trans (congrArg Finset.card (P.regions_union i))
  have ha : (∑ U ∈ P.regions i, budget a U) ≤ 2 * T.card := by
    have hu : budget a ((P.regions i).biUnion id) = ∑ U ∈ P.regions i, budget a U :=
      Finset.sum_biUnion hdis
    rw [← hu]
    exact (budget_mono a (Finset.subset_univ _)).trans_eq
      ((build_budget G T.toList).trans (by rw [Finset.length_toList]))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs] at hsum
  unfold levelWork descriptors
  rw [map_filterMap_sum, Finset.sum_map_toList]
  change 4 * (endpoints G T).card + (∑ U ∈ P.regions i, f U) ≤ _
  have := support_size G T
  omega

variable [Fintype E]

/-- One-time adjacency preparation, all levels, and a single scan of
levels per input, with two endpoint lookups and a constant allowance for
writing the final connector and branch records. The extra per-level
allowance includes empty requests. -/
noncomputable def layoutWork (N : ℕ) :=
  20 * T.card + (∑ i ∈ Finset.range (1 + Nat.clog 2 (2 * N)), levelWork inc P i) +
    (2 * (1 + Nat.clog 2 (2 * N)) + 8) * Fintype.card E + 4 * (1 + Nat.clog 2 (2 * N))

theorem layoutWork_bound (he : ∀ x, (inc x).map Prod.fst = build G T.toList x) (N : ℕ) :
    layoutWork inc P N ≤ 78 * (1 + Nat.clog 2 (2 * N)) * (Fintype.card E + 1) := by
  let L := 1 + Nat.clog 2 (2 * N)
  have h : (∑ i ∈ Finset.range L, levelWork inc P i) ≤ L * (48 * T.card) := by
    simpa using Finset.sum_le_sum (s := Finset.range L) (fun i _ => levelWork_bound inc P he i)
  have h₀ := T.card_le_univ
  have h₁ := Nat.mul_le_mul_left L h₀
  have h₂ : Fintype.card E ≤ L * Fintype.card E := Nat.le_mul_of_pos_left _ (by unfold L; omega)
  unfold layoutWork
  change 20 * T.card + (∑ i ∈ Finset.range L, levelWork inc P i) +
    (2 * L + 8) * Fintype.card E + 4 * L ≤ 78 * L * (Fintype.card E + 1)
  rw [Nat.mul_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  rw [Nat.mul_left_comm] at h
  omega

/-- A family of calls may have different active vertex counts and different
graph restrictions. The uniform bound only needs each local label count. -/
theorem layout_total {X : Type*} (S : Finset X) (work labels : X → ℕ) (N : ℕ)
    (hw : ∀ x ∈ S, work x ≤ 78 * (1 + Nat.clog 2 (2 * N)) * (labels x + 1)) :
    ∑ x ∈ S, work x ≤ 78 * (1 + Nat.clog 2 (2 * N)) * ∑ x ∈ S, (labels x + 1) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hw

end GraphicMI.LGraph.TreeCuts.Search.Indexed
