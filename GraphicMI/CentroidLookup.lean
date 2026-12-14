module

public import GraphicMI.CentroidLevel
public import GraphicMI.Network

/-!
# Indexed hierarchy records and gate pointers

A gate is addressed by its level and child vertex. Empty cells are roots
and have no gate. Thus the oracle can read a parent or an output edge
without searching a region, even when the same edge occurs on many levels.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E}
  {m N : ℕ} (slot : V → Option (Fin m))

abbrev Rows (V E : Type*) (m N : ℕ) :=
  Vector (Vector (Option (Row V E)) m) (1 + Nat.clog 2 (2 * N))

def tables [DecidableEq V] (adj : V → List V) (inc : V → List (V × E))
    (blocks : Level N → List (Block V)) : Rows V E m N :=
  Vector.ofFn fun i => level slot adj inc (blocks i)

variable (z : Rows V E m N)

def read (i : Level N) (x : V) : Option (Row V E) := get slot none z[i.val] x

def gateAt (i : Level N) (x : V) : Option (Level N × V) :=
  (read slot z i x).map (fun _ => (i,x))

def sideAt (i : Level N) (x : V) : Option E :=
  (read slot z i x).map Row.branch

def parentAt (g : Level N × V) : Option (Level N × V) :=
  (read slot z g.1 g.2).bind (fun t => gateAt slot z g.1 t.parent)

def exitAt (g : Level N × V) : Option E :=
  (read slot z g.1 g.2).map Row.label

def depthAt (g : Level N × V) : ℕ :=
  ((read slot z g.1 g.2).map Row.depth).getD 0

variable [Fintype V] [DecidableEq V] [DecidableEq E] (P : TreeCuts G T)

def Accurate : Prop :=
  ∀ (i : Level N) (x : V), Correct P (P.hierarchy.root i x) x (read slot z i x)

theorem tables_accurate (hs : Numbering slot (endpoints G T)) (N : ℕ) :
    Accurate slot (tables slot (build G T.toList) (get slot [] (labelled slot G T.toList))
      (fun i : Level N => descriptors P i)) P := by
  intro i x
  rw [read, tables, Vector.getElem_ofFn]
  exact level_spec _ _ _ hs (labelled_correct slot hs).1 i x

variable {slot z P}

omit [DecidableEq V] in
theorem Accurate.side (h : Accurate slot z P) (i : Level N) (x : V) :
    sideAt slot z i x = P.branch (P.hierarchy.root i x) x := by
  have hv := h i x
  unfold sideAt
  cases hr : read slot z i x with
  | none =>
    rw [hr] at hv
    exact ((P.branch_none (P.root_joined i x).symm).mpr hv).symm
  | some t =>
    rw [hr] at hv
    exact (show Present P _ _ t from hv).branch.symm

theorem Accurate.gate (h : Accurate slot z P) (i : Level N) (x : V) :
    gateAt slot z i x = (P.locate i x).map Subtype.val := by
  have hv := h i x
  unfold gateAt
  cases hr : read slot z i x with
  | none =>
    rw [hr] at hv
    have hx : P.hierarchy.root i x = x := hv
    rw [(P.locate_none i x).mpr hx.symm]
    rfl
  | some t =>
    rw [hr] at hv
    have hn := (show Present P _ _ t from hv).ne
    simp [locate, hn]

omit [DecidableEq V] in
theorem Accurate.present (h : Accurate slot z P) (g : P.Site N) :
    ∃ t, read slot z g.level g.child = some t ∧ Present P g.center g.child t := by
  have hv := h g.level g.child
  cases hr : read slot z g.level g.child with
  | none =>
    rw [hr] at hv
    exact (g.property (show g.center = g.child from hv).symm).elim
  | some t =>
    rw [hr] at hv
    exact ⟨t, rfl, hv⟩

variable (A : P.Placement N)

omit [DecidableEq V] in
theorem Accurate.row (h : Accurate slot z P) (g : P.Site N) :
    ∃ t, read slot z g.level g.child = some t ∧ t.parent = g.step.parent ∧
      t.label = g.step.edge.val ∧ t.depth = P.dist g.child g.center := by
  obtain ⟨t, hr, ht⟩ := h.present g
  have he : t.label = g.step.edge.val :=
    P.first_unique (P.root_joined g.level g.child) ht.edge (ht.ends.imp And.left And.left)
      g.step.on_path g.step.child_incident
  have hp : t.parent = g.step.parent := by
    have h₁ := ht.ends
    rw [he] at h₁
    have h₂ := g.step.ends
    grind
  exact ⟨t, hr, hp, he, ht.depth⟩

theorem Accurate.up (h : Accurate slot z P) (g : P.Site N) :
    parentAt slot z g.val = (A.gates.up g).map Subtype.val := by
  obtain ⟨t, hr, hp, _⟩ := h.row g
  change (read slot z g.level g.child).bind _ = _
  rw [hr]
  simp only [Option.bind_some, hp]
  exact h.gate _ _

theorem Accurate.exit (h : Accurate slot z P) (g : P.Site N) :
    exitAt slot z g.val = some (A.gates.exit g).val := by
  obtain ⟨t, hr, _, he, _⟩ := h.row g
  change (read slot z g.level g.child).map Row.label = _
  simp only [hr, Option.map_some, he]
  rfl

theorem Accurate.depth (h : Accurate slot z P) (g : P.Site N) :
    depthAt slot z g.val = A.realization.depth g := by
  obtain ⟨t, hr, _, _, hd⟩ := h.row g
  change ((read slot z g.level g.child).map Row.depth).getD 0 = _
  simp only [hr, Option.map_some, Option.getD_some, hd]
  rfl

end GraphicMI.LGraph.TreeCuts.Search.Indexed
