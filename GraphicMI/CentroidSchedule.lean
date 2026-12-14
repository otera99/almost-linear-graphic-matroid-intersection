module

public import GraphicMI.CentroidBuckets
public import GraphicMI.CentroidTrace

/-!
# From one level to the next

Only the current level's records are used when grouping its child blocks.
A scan of the active vertices emits one descriptor for each nonempty
bucket. The seed parameter records the tie-breaking convention of the
reference hierarchy. In particular it is not a precomputed centroid.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} [DecidableEq V]
  {G : LGraph V E} {T : Finset E} {m N : ℕ}
  (slot : V → Option (Fin m)) (key seed : V → V) (adj : V → List V)

namespace Grouping

def make (s : State V m) (p : V) : Block V :=
  let b := bag slot s p
  ⟨b.1, localId slot key s p, seed p, (b.2.map (fun x => (adj x).length)).sum⟩

def schedule (vs : List V) : List (Block V) :=
  let s := run slot key vs
  (vs.filter (fun p => decide (key p = p))).map (make slot key seed adj s)

end Grouping

variable [Fintype V] [DecidableEq E] {P : TreeCuts G T}

structure Schedule (P : TreeCuts G T) (i : ℕ) (bs : List (Block V)) : Prop where
  sound : ∀ b ∈ bs, ∃ U ∈ P.regions i, Ready (build G T.toList) U b
  covers : ∀ x ∈ endpoints G T, ∃ b ∈ bs, Ready (build G T.toList) (P.hierarchy.block i x) b

variable {slot} {z : Rows V E m N}

theorem Accurate.schedule (h : Accurate slot z P) (hs : Numbering slot (endpoints G T))
    (i : Level N) (vs : List V) (hn : vs.Nodup)
    (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hseed : ∀ x ∈ endpoints G T, ∀ y,
      (P.hierarchy.block (i.val+1) x).toList.headD y = seed (childKey slot z G i x)) :
    Schedule P (i.val + 1)
      (Grouping.schedule slot (childKey slot z G i) seed (build G T.toList) vs) := by
  let key := childKey slot z G i
  let s := Grouping.run slot key vs
  let make := Grouping.make slot key seed (build G T.toList) s
  have hv := Grouping.run_valid slot key hs (fun _ hx => h.key_active i hx) vs hn
    (fun v => (hm v).mp)
  have ready (x) (hx : x ∈ endpoints G T) :
      Ready (build G T.toList) (P.hierarchy.block (i.val + 1) x) (make (key x)) := by
    obtain ⟨he, hc, hu⟩ := h.child_groups hs i vs hn hm x hx
    refine ⟨hc, hu, hseed _ hx, ?_⟩
    unfold budget
    rw [← he]
    exact (List.sum_toFinset _ (hv.nodup _)).symm
  constructor
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hmem, he⟩ := List.mem_filter.mp hp
    have hfix : key p = p := of_decide_eq_true he
    have hp' := (hm p).mp hmem
    have hh := ready p hp'
    rw [hfix] at hh
    exact ⟨_, Finset.mem_image_of_mem _ hp', hh⟩
  · intro x hx
    refine ⟨make (key x), List.mem_map.mpr ⟨key x, ?_, rfl⟩, ready x hx⟩
    exact List.mem_filter.mpr ⟨(hm _).mpr (h.key_active i hx),
      decide_eq_true ((h.key_iff i x _).mpr (h.key_mem i x))⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Whenever two arrays agree at the current level, building the child
schedule reads the same keys even if all later levels are arbitrary. -/
theorem key_congr {z' : Rows V E m N} (i : Level N) (he : z[i.val] = z'[i.val]) :
    childKey slot z G i = childKey slot z' G i := by
  funext x
  simp only [childKey, sideAt, read, he]
  rfl

theorem Schedule.level_spec {bs : List (Block V)} {i : ℕ}
    (h : Schedule P i bs) (hs : Numbering slot (endpoints G T))
    {inc : V → List (V × E)} (hi : Labelled G T inc) (x : V) :
    Correct P (P.hierarchy.root i x) x
      (get slot none (level slot (build G T.toList) inc bs) x) := by
  have hsound := h.sound
  have go (l : List (Block V)) (hl : ∀ b ∈ l, ∃ U ∈ P.regions i, Ready (build G T.toList) U b) :
      let entry := get slot none (level slot (build G T.toList) inc l) x
      Correct P (P.hierarchy.root i x) x entry ∨
        (entry = none ∧ ∀ b ∈ l, ¬ Ready (build G T.toList) (P.hierarchy.block i x) b) := by
    induction l with
    | nil => right; simp [level, get_replicate]
    | cons b l ih =>
      obtain ⟨U, hu, hb⟩ := hl b (List.mem_cons_self ..)
      let old := level slot (build G T.toList) inc l
      obtain ⟨hc, hout⟩ := emit_spec slot inc P hs hi i U hu hb old
      have he : level slot (build G T.toList) inc (b :: l) =
          emit slot (build G T.toList) inc old b := by simp [level, old]
      rw [he]
      by_cases hx : x ∈ U
      · exact .inl (hc x hx)
      dsimp only
      rw [hout x hx]
      rcases ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) with hv | ⟨hm, hn⟩
      · exact .inl hv
      right
      refine ⟨hm, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · intro hp
        have hmem := hp.indices.mem x
        exact hx ((hb.indices.mem x).mp (hmem.mpr (P.hierarchy.mem_block _ _)))
      · exact hn _ ha
  rcases go bs hsound with hc | ⟨hn, hb⟩
  · exact hc
  rw [hn]
  by_cases hx : x ∈ endpoints G T
  · obtain ⟨b, hmem, hv⟩ := h.covers x hx
    exact (hb b hmem hv).elim
  · change P.hierarchy.root i x = x
    by_contra hne
    obtain ⟨e, he, ends⟩ := P.first_edge (P.root_joined i x) (Ne.symm hne)
    have ht := (P.mem_path.mp he).1
    exact hx (Finset.mem_union.mpr (ends.imp (fun h => Finset.mem_image.mpr ⟨e, ht, h⟩)
      (fun h => Finset.mem_image.mpr ⟨e, ht, h⟩)))

end GraphicMI.LGraph.TreeCuts.Search.Indexed
