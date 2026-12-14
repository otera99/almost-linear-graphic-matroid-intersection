module

public import GraphicMI.CentroidRows

/-!
# One indexed table per hierarchy level

The input descriptors of a level specify the blocks, including a local
vertex numbering and the sum of the incident degrees. A single shared
table indexed by the active vertices suffices for the output: blocks
write disjoint sets of records. No per-edge reconstruction of a block
or its center is needed.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E}
  {m : ℕ} (slot : V → Option (Fin m)) (adj : V → List V) (inc : V → List (V × E))

structure Block (V : Type*) where
  n : ℕ
  localId : V → Option (Fin n)
  seed : V
  fuel : ℕ

structure Ready (U : Finset V) (B : Block V) : Prop where
  size : B.n = U.card
  indices : Numbering B.localId U
  start : ∀ x, U.toList.headD x = B.seed
  fuel : B.fuel = budget adj U

def discovery (b : Block V) : V × List (V × V) :=
  let c := runCenter b.localId adj b.seed b.fuel
  (c, (walk b.localId adj b.fuel (start b.localId adj c)).pairs)

variable [DecidableEq V]

def emit (t : Vector (Option (Row V E)) m) (b : Block V) :=
  let d := discovery adj b
  fill slot inc t d.1 d.2

def level (bs : List (Block V)) : Vector (Option (Row V E)) m :=
  bs.reverse.foldl (emit slot adj inc) (Vector.replicate m none)

/-- An abstract description of the input provided by a grouping of a
level. Its chosen numbering does not affect the computed records. -/
noncomputable def describe (adj : V → List V) (U : Finset V) : Option (Block V) :=
  match U.toList with
  | [] => none
  | v :: _ => some ⟨U.card, numbering U, v, budget adj U⟩

omit [DecidableEq V] in
theorem describe_ready {U : Finset V} (hn : U.Nonempty) :
    ∃ b, describe adj U = some b ∧ Ready adj U b := by
  unfold describe
  cases he : U.toList with
  | nil =>
    obtain ⟨v, hv⟩ := hn
    exact (List.not_mem_nil (he ▸ Finset.mem_toList.mpr hv)).elim
  | cons v vs => exact ⟨_, rfl, rfl, numbering_spec U, by intro x; rw [he]; rfl, rfl⟩

variable [Fintype V] [DecidableEq E] (P : TreeCuts G T)

/-- Recover the exact order for a block, including tie-breaking. -/
theorem discovery_spec (i : ℕ) (x : V) {B : Block V}
    (hb : Ready (build G T.toList) (P.hierarchy.block i x) B) :
    (discovery (build G T.toList) B).1 = P.hierarchy.root i x ∧
      Order G T (P.hierarchy.root i x) (P.hierarchy.block i x)
        (discovery (build G T.toList) B).2 := by
  have hr := hierarchy_center B.localId P hb.indices
    (P.hierarchy.block_good i x) (P.hierarchy.block_nonempty i x) x
  have heq : runCenter B.localId (build G T.toList) B.seed B.fuel = P.hierarchy.root i x := by
    rw [← hb.start x, hb.fuel]
    have hdec : build G T.toList = @build V E (Classical.typeDecidableEq V) G T.toList := by
      congr 1
      exact Subsingleton.elim _ _
    rw [hdec]
    exact hr
  refine ⟨heq, ?_⟩
  unfold discovery
  dsimp only
  rw [heq, hb.fuel]
  have hwalk := congrArg State.pairs
    (walk_eq B.localId (build G T.toList) hb.indices (budget (build G T.toList)
      (P.hierarchy.block i x)) (start B.localId (build G T.toList) (P.hierarchy.root i x)))
  rw [start_eq _ _ hb.indices (P.hierarchy.root_mem i x)] at hwalk
  unfold view at hwalk
  dsimp only at hwalk
  rw [hwalk]
  exact order (build G T.toList) _ (build_correct G T) hb.indices.mem
    (P.region_connected (P.hierarchy.block_good i x)) (P.hierarchy.root_mem i x)

theorem emit_spec (hs : Numbering slot (endpoints G T)) (hi : Labelled G T inc)
    (i : ℕ) (U : Finset V) (hu : U ∈ P.regions i) {B : Block V}
    (hb : Ready (build G T.toList) U B) (t : Vector (Option (Row V E)) m) :
    let out := get slot none (emit slot (build G T.toList) inc t B)
    (∀ y ∈ U, Correct P (P.hierarchy.root i y) y (out y)) ∧
    (∀ y ∉ U, out y = get slot none t y) := by
  have hu' : U ⊆ endpoints G T := by
    intro y hy
    rw [← P.regions_union i]
    exact Finset.mem_biUnion.mpr ⟨U, hu, hy⟩
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨heq, ho⟩ := discovery_spec P i x hb
  unfold emit
  dsimp only
  rw [heq]
  obtain ⟨hc, hout⟩ := fill_spec P slot inc hs hi ho hu' t
  exact ⟨fun y hy => by rw [P.hierarchy.root_eq i x y hy]; exact hc y hy, hout⟩

noncomputable def descriptors (i : ℕ) : List (Block V) :=
  (P.regions i).toList.filterMap (describe (build G T.toList))

theorem level_spec (hs : Numbering slot (endpoints G T)) (hi : Labelled G T inc)
    (i : ℕ) (x : V) :
    Correct P (P.hierarchy.root i x) x
      (get slot none (level slot (build G T.toList) inc (descriptors P i)) x) := by
  by_cases h : x ∈ endpoints G T
  · have hex : ∃ U ∈ (P.regions i).toList, x ∈ U := by
      rw [← P.regions_union i, Finset.mem_biUnion] at h
      simpa using h
    have hgood : ∀ U ∈ (P.regions i).toList, U ∈ P.regions i := fun _ => Finset.mem_toList.mp
    unfold descriptors level
    rw [List.foldl_reverse]
    generalize (P.regions i).toList = us at *
    induction us with
    | nil => simp at hex
    | cons U us ih =>
      have hu := hgood U (List.mem_cons_self ..)
      have hne : U.Nonempty := by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        exact P.hierarchy.block_nonempty i v
      obtain ⟨B, he, hb⟩ := describe_ready (build G T.toList) hne
      rw [List.filterMap_cons, he]
      dsimp only
      obtain ⟨hx, hout⟩ := emit_spec slot inc P hs hi i U hu hb
        ((us.filterMap (describe (build G T.toList))).foldr
          (fun b t => emit slot (build G T.toList) inc t b) (Vector.replicate m none))
      by_cases hx' : x ∈ U
      · exact hx x hx'
      rw [List.foldr_cons, hout x hx']
      exact ih (by simpa [hx'] using hex) (fun W hW => hgood W (List.mem_cons_of_mem _ hW))
  · have hx : slot x = none := by
      cases he : slot x with
      | none => rfl
      | some j => exact (h ((hs.mem x).mp (by simp [he]))).elim
    simp only [get, hx, Option.elim_none, Correct]
    by_contra hn
    have hc : P.Region (P.hierarchy.block i x) := P.hierarchy.block_good i x
    have hj := hc.joined (P.hierarchy.mem_block i x) (P.hierarchy.root_mem i x)
    obtain ⟨e, he, ends⟩ := P.first_edge hj (Ne.symm hn)
    have ht := (P.mem_path.mp he).1
    exact h (Finset.mem_union.mpr (ends.imp (fun h => Finset.mem_image.mpr ⟨e,ht,h⟩)
      (fun h => Finset.mem_image.mpr ⟨e,ht,h⟩)))

end GraphicMI.LGraph.TreeCuts.Search.Indexed
