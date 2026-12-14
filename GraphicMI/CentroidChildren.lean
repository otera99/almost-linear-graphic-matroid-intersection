module

public import GraphicMI.CentroidInputs

/-!
# Child blocks by indexed keys

The key of a child block is its vertex adjacent to the old center.
The center gives its own singleton key. This uses one lookup of the
branch label and at most one further vertex lookup, and has no collisions
between different old regions.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E}
  {m N : ℕ} (slot : V → Option (Fin m)) (z : Rows V E m N)

def childKey (G : LGraph V E) (i : Level N) (x : V) : V :=
  match sideAt slot z i x with
  | none => x
  | some e => if (read slot z i (G.src e)).isSome then G.src e else G.dst e

variable [Fintype V] [DecidableEq E] {P : TreeCuts G T} {slot z}

theorem Accurate.read_none (h : Accurate slot z P) (i : Level N) (x : V) :
    read slot z i x = none ↔ P.hierarchy.root i x = x := by
  have hv := h i x
  cases hh : read slot z i x with
  | none =>
    rw [hh] at hv
    exact iff_of_true rfl hv
  | some t =>
    rw [hh] at hv
    exact iff_of_false (by simp) (Ne.symm (show Present P _ _ t from hv).ne)

theorem Accurate.key_mem (h : Accurate slot z P) (i : Level N) (x : V) :
    childKey slot z G i x ∈ P.hierarchy.block (i.val + 1) x := by
  unfold childKey
  rw [h.side]
  cases hb : P.branch (P.hierarchy.root i x) x with
  | none => exact P.hierarchy.mem_block _ _
  | some e =>
    have hc : P.Region (P.hierarchy.block i x) := P.hierarchy.block_good i x
    have hx := P.hierarchy.mem_block i x
    have hr := P.hierarchy.root_mem i x
    have hj := (P.root_joined i x).symm
    obtain ⟨he, hr'⟩ := (P.branch_iff hj).mp hb
    have hs := hc.closed hr hx he (z := G.src e) (Or.inl rfl)
    have hd := hc.closed hr hx he (z := G.dst e) (Or.inr rfl)
    have hn : G.src e ≠ G.dst e := fun eq => P.separates _ (P.mem_path.mp he).1 (congrArg _ eq)
    have heq : read slot z i (G.src e) = none ↔ P.hierarchy.root i x = G.src e := by
      rw [h.read_none, P.hierarchy.root_eq _ _ _ hs]
    dsimp only
    rw [P.hierarchy.mem_block_succ]
    split
    next h₁ =>
      have hne := mt heq.mpr (Option.isSome_iff_ne_none.mp h₁)
      exact ⟨hs, P.branch_vertex hj he (Or.inl rfl) hne⟩
    next h₀ =>
      have he' : P.hierarchy.root i x = G.src e :=
        heq.mp (by cases hh : read slot z i (G.src e) <;> simp_all)
      exact ⟨hd, P.branch_vertex hj he (Or.inr rfl) (he' ▸ hn)⟩

theorem Accurate.key_iff (h : Accurate slot z P) (i : Level N) (x y : V) :
    childKey slot z G i y = childKey slot z G i x ↔ y ∈ P.hierarchy.block (i.val + 1) x := by
  constructor
  · intro heq
    have hy := h.key_mem i y
    have hx := h.key_mem i x
    rw [heq] at hy
    rw [← P.hierarchy.block_eq _ x _ hx, P.hierarchy.block_eq _ y _ hy]
    exact P.hierarchy.mem_block _ _
  · intro hm
    obtain ⟨hy, hb⟩ := (P.hierarchy.mem_block_succ _ _ _).mp hm
    have hr := P.hierarchy.root_eq _ _ _ hy
    unfold childKey
    rw [h.side, h.side, hr]
    change P.branch (P.hierarchy.root i x) y = P.branch (P.hierarchy.root i x) x at hb
    rw [hb]
    cases he : P.branch (P.hierarchy.root i x) x with
    | some => rfl
    | none =>
      have hx := (P.branch_none (P.root_joined i x).symm).mp he
      have hy' := (P.branch_none (P.root_joined i y).symm).mp
        ((congrArg (fun v => P.branch v y) hr).trans (hb.trans he))
      exact hy'.symm.trans (hr.trans hx)

variable [DecidableEq V]

theorem block_endpoints (P : TreeCuts G T) (i : ℕ) {x : V} (hx : x ∈ endpoints G T) :
    P.hierarchy.block i x ⊆ endpoints G T := by
  intro y hy
  rw [← P.regions_union i]
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hx, hy⟩

theorem Accurate.key_active (h : Accurate slot z P) (i : Level N)
    {x : V} (hx : x ∈ endpoints G T) : childKey slot z G i x ∈ endpoints G T :=
  block_endpoints P _ hx (h.key_mem i x)

end GraphicMI.LGraph.TreeCuts.Search.Indexed
