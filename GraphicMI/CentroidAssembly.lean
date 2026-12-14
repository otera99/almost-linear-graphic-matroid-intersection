module

public import GraphicMI.CentroidSchedule

/-!
# Sequential construction of the hierarchy arrays

The program receives a schedule for the initial connected components
and a seed for breaking ties in each child block. It computes each
subsequent schedule by classifying vertices with the row just written.
The reference tables used in the correctness proof are never read by
the program.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {m N : ℕ}
  (slot : V → Option (Fin m)) [DecidableEq V]

namespace Assembly

structure State (V E : Type*) (m N : ℕ) where
  rows : Rows V E m N
  blocks : List (Block V)

variable (G) (adj : V → List V) (inc : V → List (V × E)) (vs : List V)
  (seeds : Level N → V → V) (initial : List (Block V))

/-- One call for each level. `previous` is a single table. The child
block dictionaries retain no reference to the full output matrix. -/
def rowKey (previous : Vector (Option (Row V E)) m) (x : V) : V :=
  match (get slot none previous x).map Row.branch with
  | none => x
  | some e => if (get slot none previous (G.src e)).isSome then G.src e else G.dst e

def step (t : State V E m N) (i : Level N) : State V E m N :=
  let a := level slot adj inc t.blocks
  ⟨t.rows.set i.val a, Grouping.schedule slot (rowKey G slot a) (seeds i) adj vs⟩

def run : ℕ → State V E m N
  | 0 => ⟨Vector.replicate _ (Vector.replicate _ none), initial⟩
  | j+1 =>
    let t := run j
    if h : j < 1 + Nat.clog 2 (2 * N) then
      step G slot adj inc vs seeds t ⟨j,h⟩
    else t

def assemble (es : List E) : Rows V E m N :=
  let adj := get slot [] (adjacency slot G es)
  let inc := get slot [] (labelled slot G es)
  (run G slot adj inc vs seeds initial (1 + Nat.clog 2 (2 * N))).rows

variable {G} [Fintype V] [DecidableEq E] (P : TreeCuts G T)

def Seeds : Prop :=
  ∀ i x y, (P.hierarchy.block (i.val+1) x).toList.headD y = seeds i x

noncomputable def reference (N : ℕ) (i : Level N) (x : V) : V :=
  (P.hierarchy.block (i.val+1) x).toList.headD x

theorem reference_spec (N : ℕ) : Seeds (reference P N) P := by
  intro i x y
  obtain ⟨b, _, hb⟩ := describe_ready (build G T.toList)
    (P.hierarchy.block_nonempty (i.val+1) x)
  exact (hb.start y).trans (hb.start x).symm

theorem schedule_zero : Schedule P 0 (descriptors P 0) := by
  constructor
  · intro b hb
    obtain ⟨U, hu, he⟩ := List.mem_filterMap.mp hb
    have hmem := Finset.mem_toList.mp hu
    refine ⟨U, hmem, ?_⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨b', he', hh⟩ := describe_ready (build G T.toList)
      (P.hierarchy.block_nonempty 0 x)
    rw [show b = b' from Option.some.inj (he.symm.trans he')]
    exact hh
  · intro x hx
    obtain ⟨b, he, hb⟩ := describe_ready (build G T.toList)
      (P.hierarchy.block_nonempty 0 x)
    exact ⟨b, List.mem_filterMap.mpr ⟨_, Finset.mem_toList.mpr
      (Finset.mem_image_of_mem _ hx), he⟩, hb⟩

structure Valid (j : ℕ) (t : State V E m N) : Prop where
  rows : ∀ i : Level N, i.val < j → ∀ x,
    Correct P (P.hierarchy.root i x) x (read slot t.rows i x)
  blocks : Schedule P j t.blocks

variable {slot vs inc seeds P}

/-- A correct single row suffices for every property of the child keys
derived from accurate tables. Extend the row in the proof only. -/
theorem extend {i : Level N} {a : Vector (Option (Row V E)) m}
    (hs : Numbering slot (endpoints G T))
    (h : ∀ x, Correct P (P.hierarchy.root i x) x (get slot none a x)) :
    ∃ z : Rows V E m N, Accurate slot z P ∧ z[i.val] = a := by
  let z := tables slot (build G T.toList) (get slot [] (labelled slot G T.toList))
    (fun i : Level N => descriptors P i)
  refine ⟨z.set i.val a, ?_, by simp⟩
  intro j x
  by_cases he : i.val = j.val
  · obtain rfl := Fin.ext he
    simpa [read] using h x
  rw [read, Vector.getElem_set_ne i.isLt j.isLt he]
  exact tables_accurate slot P hs N j x

theorem step_spec (hs : Numbering slot (endpoints G T)) (hi : Labelled G T inc)
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hd : Seeds seeds P) {i : Level N} {t : State V E m N}
    (h : Valid slot P i.val t) :
    Valid slot P (i.val + 1) (step G slot (build G T.toList) inc vs seeds t i) := by
  let a := level slot (build G T.toList) inc t.blocks
  have hc := h.blocks.level_spec hs hi
  constructor
  · intro j hj x
    by_cases he : i.val = j.val
    · obtain rfl := Fin.ext he
      simpa [read, step] using hc x
    rw [read, step]
    dsimp only
    rw [Vector.getElem_set_ne i.isLt j.isLt he]
    exact h.rows j (by omega) x
  · obtain ⟨z, hz, he⟩ := extend (i := i) hs hc
    have hk : rowKey G slot a = childKey slot z G i := by
      funext x
      simp only [rowKey, childKey, sideAt, read, he]
      rfl
    change Schedule P _ (Grouping.schedule slot (rowKey G slot a) _ _ _)
    rw [hk]
    apply hz.schedule _ hs i vs hn hm
    intro x _ y
    rw [← P.hierarchy.block_eq _ x _ (hz.key_mem i x)]
    exact hd _ _ _

theorem run_spec (hs : Numbering slot (endpoints G T)) (hi : Labelled G T inc)
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hd : Seeds seeds P) (hb : Schedule P 0 initial)
    {j : ℕ} (hj : j ≤ 1 + Nat.clog 2 (2*N)) :
    Valid slot P j (run G slot (build G T.toList) inc vs seeds initial j) := by
  induction j with
  | zero => exact ⟨fun i hi => (Nat.not_lt_zero _ hi).elim, hb⟩
  | succ j ih =>
    have hlt := Nat.lt_of_succ_le hj
    rw [run, dite_eq_left hlt]
    exact step_spec hs hi hn hm hd (i := ⟨j,hlt⟩) (ih (Nat.le_of_lt hlt))

theorem assemble_spec (hs : Numbering slot (endpoints G T))
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T)
    (hd : Seeds seeds P) (hb : Schedule P 0 initial) :
    Accurate slot (assemble G slot vs seeds initial T.toList) P := by
  have he : ∀ e ∈ T.toList, G.src e ∈ endpoints G T ∧ G.dst e ∈ endpoints G T := by
    intro e he
    have ht := Finset.mem_toList.mp he
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
  unfold assemble
  rw [adjacency_eq slot hs _ he]
  exact fun i => (run_spec initial hs (labelled_correct slot hs).1 hn hm hd hb
    le_rfl).rows i i.isLt

end Assembly

end GraphicMI.LGraph.TreeCuts.Search.Indexed
