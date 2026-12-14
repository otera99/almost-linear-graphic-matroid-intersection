module

public import GraphicMI.CentroidChildren

/-!
# Grouping vertices and assigning local indices

A single scan pushes a vertex into its bucket and records the old bucket
size as its local index. A fixed pair of global tables therefore supports
every child of a level. No child allocates a dictionary of global size.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

namespace Grouping

variable {V : Type*} {m : ℕ} {W : Finset V}
  (slot : V → Option (Fin m)) (key : V → V)

structure State (V : Type*) (m : ℕ) where
  bags : Vector (ℕ × List V) m
  ids : Vector ℕ m

def bag (s : State V m) := get slot (0, []) s.bags

def index (s : State V m) := get slot 0 s.ids

def add (s : State V m) (x : V) : State V m :=
  let p := key x
  let b := bag slot s p
  ⟨put slot s.bags p (b.1 + 1, x :: b.2), put slot s.ids x b.1⟩

def run (vs : List V) : State V m :=
  vs.reverse.foldl (add slot key) ⟨Vector.replicate m (0, []), Vector.replicate m 0⟩

variable [DecidableEq V]

structure Valid (s : State V m) (vs : List V) : Prop where
  mem : ∀ p x, x ∈ (bag slot s p).2 ↔ x ∈ vs ∧ key x = p
  size : ∀ p, (bag slot s p).1 = (bag slot s p).2.length
  nodup : ∀ p, (bag slot s p).2.Nodup
  bound : ∀ x ∈ vs, index slot s x < (bag slot s (key x)).1
  unique : ∀ x ∈ vs, ∀ y ∈ vs, key x = key y → index slot s x = index slot s y → x = y

private theorem add_spec (hs : Numbering slot W) (hk : ∀ x ∈ W, key x ∈ W)
    {s : State V m} {vs : List V} (hv : Valid slot key s vs) {x : V}
    (hx : x ∈ W) (hn : x ∉ vs) : Valid slot key (add slot key s x) (x :: vs) := by
  let s' := add slot key s x
  have b (p) : bag slot s' p =
      if p = key x then ((bag slot s (key x)).1 + 1, x :: (bag slot s (key x)).2)
      else bag slot s p := by
    unfold s' add bag
    dsimp only
    rw [get_put slot hs _ _ (hk x hx), Function.update_apply]
  have j (y) : index slot s' y =
      if y = x then (bag slot s (key x)).1 else index slot s y := by
    unfold s' add index
    dsimp only
    rw [get_put slot hs _ _ hx, Function.update_apply]
  have old (y) (hy : y ∈ vs) : index slot s' y = index slot s y := by
    have hne : y ≠ x := by rintro rfl; contradiction
    rw [j, ite_eq_right hne]
  have less (y) (hy : y ∈ vs) (he : key x = key y) :
      index slot s' y < index slot s' x := by
    rw [old y hy, j, ite_eq_left rfl, he]
    exact hv.bound _ hy
  change Valid slot key s' _
  constructor
  · intro p y
    rw [b]
    split
    · subst p
      simp only [List.mem_cons, hv.mem]
      grind
    · simp only [hv.mem, List.mem_cons]
      grind
  · intro p
    rw [b]
    split <;> simp [hv.size]
  · intro p
    rw [b]
    split
    · simp [List.nodup_cons, hv.nodup, hv.mem, hn]
    · exact hv.nodup _
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [j, b]
    · rw [old y hy, b]
      split
      next he => rw [← he]; exact Nat.lt_succ_of_lt (hv.bound _ hy)
      next => exact hv.bound _ hy
  · intro y hy z hz he hij
    rcases List.mem_cons.mp hy with rfl | hy₀ <;> rcases List.mem_cons.mp hz with rfl | hz₀
    · rfl
    · exact ((less z hz₀ he).ne hij.symm).elim
    · exact ((less y hy₀ he.symm).ne hij).elim
    · rw [old y hy₀, old z hz₀] at hij
      exact hv.unique _ hy₀ _ hz₀ he hij

theorem run_valid (hs : Numbering slot W) (hk : ∀ x ∈ W, key x ∈ W)
    (vs : List V) (hn : vs.Nodup) (hv : ∀ x ∈ vs, x ∈ W) :
    Valid slot key (run slot key vs) vs := by
  induction vs with
  | nil => constructor <;> simp [run, bag, get_replicate]
  | cons x vs ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hn
    have heq : run slot key (x :: vs) = add slot key (run slot key vs) x := by
      simp [run]
    rw [heq]
    exact add_spec _ _ hs hk (ih hnd fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (hv x (List.mem_cons_self ..)) hx

/-- Return the position in this particular bucket. The bounds check is
only needed to make the implementation total on malformed tables. -/
def localId (s : State V m) (p x : V) : Option (Fin (bag slot s p).1) :=
  if h : (slot x).isSome = true ∧ key x = p ∧ index slot s x < (bag slot s p).1
  then some ⟨_, h.2.2⟩ else none

theorem numbering (hs : Numbering slot W) {vs : List V} (hm : ∀ x, x ∈ vs ↔ x ∈ W)
    (hv : Valid slot key (run slot key vs) vs) (p : V) :
    Numbering (localId slot key (run slot key vs) p) (bag slot (run slot key vs) p).2.toFinset := by
  constructor
  · intro x
    rw [List.mem_toFinset, hv.mem]
    unfold localId
    split
    next h => exact iff_of_true rfl ⟨(hm x).mpr ((hs.mem x).mp h.1), h.2.1⟩
    next h =>
      refine iff_of_false (by simp) ?_
      rintro ⟨hx, he⟩
      exact h ⟨(hs.mem x).mpr ((hm x).mp hx), he, by rw [← he]; exact hv.bound _ hx⟩
  · intro x y i hx hy
    unfold localId at hx hy
    split at hx
    next h =>
      split at hy
      next k =>
        have eq := congrArg Fin.val (Option.some.inj (hx.trans hy.symm))
        exact hv.unique x ((hm x).mpr ((hs.mem x).mp h.1))
          y ((hm y).mpr ((hs.mem y).mp k.1)) (h.2.1.trans k.2.1.symm) eq
      next => contradiction
    next => contradiction

end Grouping

variable {V E : Type*} {m N : ℕ} {G : LGraph V E} {T : Finset E}
  [Fintype V] [DecidableEq V] [DecidableEq E] {P : TreeCuts G T}
  {slot : V → Option (Fin m)} {z : Rows V E m N}

theorem Accurate.child_groups (h : Accurate slot z P) (hs : Numbering slot (endpoints G T))
    (i : Level N) (vs : List V) (hn : vs.Nodup)
    (hm : ∀ v, v ∈ vs ↔ v ∈ endpoints G T) :
    let key := childKey slot z G i
    let s := Grouping.run slot key vs
    ∀ x ∈ endpoints G T,
      let b := Grouping.bag slot s (key x)
      b.2.toFinset = P.hierarchy.block (i.val + 1) x ∧
      b.1 = (P.hierarchy.block (i.val + 1) x).card ∧
      Numbering (Grouping.localId slot key s (key x)) (P.hierarchy.block (i.val + 1) x) := by
  let key := childKey slot z G i
  let s := Grouping.run slot key vs
  have hv := Grouping.run_valid slot key hs (fun _ hx => h.key_active i hx) vs hn
    (fun v => (hm v).mp)
  dsimp only
  intro x hx
  have heq : (Grouping.bag slot s (key x)).2.toFinset = P.hierarchy.block (i.val + 1) x := by
    ext y
    rw [List.mem_toFinset, show y ∈ (Grouping.bag slot s (key x)).2 ↔ _ from hv.mem _ _,
      hm, show key y = key x ↔ _ from h.key_iff i x y]
    exact and_iff_right_of_imp (fun hy => block_endpoints P _ hx hy)
  refine ⟨heq, ?_, ?_⟩
  · change (Grouping.bag slot s (key x)).1 = _
    rw [← heq]
    exact (hv.size _).trans (List.toFinset_card_of_nodup (hv.nodup _)).symm
  · rw [← heq]
    exact Grouping.numbering slot key hs hm hv _

end GraphicMI.LGraph.TreeCuts.Search.Indexed
