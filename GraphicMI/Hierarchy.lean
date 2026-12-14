module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

/-!
# Halving a partition into branches

For §5.1, the initial blocks are connected components of a forest and
the branches at a centroid are the components remaining upon deletion,
together with the singleton centroid. The argument here needs just the
partition property, closure of good regions and the halving inequality.
Singletons are retained, so all levels are defined on every vertex.
-/

@[expose] public section

namespace GraphicMI

/-- `center U x` may fall back on `x` when `U` is empty. For a nonempty
good block it is required to be independent of that argument. -/
structure Hierarchy (V B : Type*) [DecidableEq B] where
  start : V → Finset V
  point : ∀ x, x ∈ start x
  same : ∀ x y, y ∈ start x → start y = start x
  Good : Finset V → Prop
  good : ∀ x, Good (start x)
  center : Finset V → V → V
  branch : V → V → B
  center_mem : ∀ U, Good U → U.Nonempty → ∀ x, center U x ∈ U
  center_eq : ∀ U, Good U → U.Nonempty → ∀ x y, center U x = center U y
  child_good : ∀ U, Good U → ∀ x ∈ U,
    Good (U.filter fun y => branch (center U x) y = branch (center U x) x)
  child_half : ∀ U, Good U → ∀ x ∈ U, 1 < U.card →
    2 * (U.filter fun y => branch (center U x) y = branch (center U x) x).card ≤ U.card

namespace Hierarchy

variable {V B : Type*} [DecidableEq B] (H : Hierarchy V B)

/-- Region containing a vertex at the given level. -/
def block : ℕ → V → Finset V
  | 0, x => H.start x
  | n + 1, x =>
    let U := block n x
    U.filter fun y => H.branch (H.center U x) y = H.branch (H.center U x) x

def root (n : ℕ) (x : V) := H.center (H.block n x) x

@[simp] theorem block_zero (x : V) : H.block 0 x = H.start x := rfl

theorem block_succ (n : ℕ) (x : V) :
    H.block (n + 1) x = (H.block n x).filter
      (fun y => H.branch (H.root n x) y = H.branch (H.root n x) x) := rfl

theorem mem_block_succ (n : ℕ) (x y : V) :
    y ∈ H.block (n + 1) x ↔
      y ∈ H.block n x ∧ H.branch (H.root n x) y = H.branch (H.root n x) x :=
  Finset.mem_filter

@[simp] theorem mem_block (n : ℕ) (x : V) : x ∈ H.block n x := by
  induction n with
  | zero => exact H.point x
  | succ n ih => exact (H.mem_block_succ n x x).mpr ⟨ih, rfl⟩

theorem block_nonempty (n : ℕ) (x : V) : (H.block n x).Nonempty :=
  ⟨x, H.mem_block n x⟩

theorem block_good (n : ℕ) (x : V) : H.Good (H.block n x) := by
  induction n with
  | zero => exact H.good x
  | succ n ih => exact H.child_good _ ih x (H.mem_block n x)

theorem block_subset {i j : ℕ} (h : i ≤ j) (x : V) : H.block j x ⊆ H.block i x := by
  induction j, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih => exact Finset.Subset.trans (Finset.filter_subset _ _) ih

/-- Vertices that are still together determine the same block. -/
theorem block_eq (n : ℕ) (x y : V) (hy : y ∈ H.block n x) :
    H.block n y = H.block n x := by
  induction n with
  | zero => exact H.same x y hy
  | succ n ih =>
    obtain ⟨hm, hb⟩ := (H.mem_block_succ n x y).mp hy
    have hr : H.root n y = H.root n x := by
      unfold root
      rw [ih hm, H.center_eq _ (H.block_good n x) (H.block_nonempty n x) y x]
    rw [block_succ, block_succ, ih hm, hr, hb]

theorem root_mem (n : ℕ) (x : V) : H.root n x ∈ H.block n x :=
  H.center_mem _ (H.block_good n x) (H.block_nonempty n x) x

theorem root_eq (n : ℕ) (x y : V) (hy : y ∈ H.block n x) :
    H.root n y = H.root n x := by
  unfold root
  rw [H.block_eq n x y hy, H.center_eq _ (H.block_good n x) (H.block_nonempty n x) y x]

/-- The estimate is needed only while the region contains two distinct
vertices. No halving condition is imposed on a singleton. -/
theorem block_bound (n : ℕ) (x y : V) (hne : x ≠ y) (hy : y ∈ H.block n x) :
    2 ^ n * (H.block n x).card ≤ (H.start x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := ((H.mem_block_succ n x y).mp hy).1
    have hl := Finset.one_lt_card.mpr ⟨x, H.mem_block n x, y, hm, hne⟩
    have hh := H.child_half _ (H.block_good n x) x (H.mem_block n x) hl
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (ih hm)

/-- Uniqueness of the level at which the endpoints first fall into
different branches. Once separated, they never lie in the same region. -/
theorem separation_unique {i j : ℕ} {x y : V}
    (hi : y ∈ H.block i x ∧ H.branch (H.root i x) x ≠ H.branch (H.root i x) y)
    (hj : y ∈ H.block j x ∧ H.branch (H.root j x) x ≠ H.branch (H.root j x) y) :
    i = j := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact hj.2 (((H.mem_block_succ j x y).mp (H.block_subset h x hi.1)).2.symm)
  · apply Nat.le_of_not_gt
    intro h
    exact hi.2 (((H.mem_block_succ i x y).mp (H.block_subset h x hj.1)).2.symm)

/-- Existence of the required region within the depth budget (14). -/
theorem separates {N : ℕ} (x y : V) (hne : x ≠ y) (hy : y ∈ H.start x)
    (hc : (H.start x).card ≤ 2 * N) :
    ∃ n < 1 + Nat.clog 2 (2 * N), y ∈ H.block n x ∧
      H.branch (H.root n x) x ≠ H.branch (H.root n x) y := by
  let d := Nat.clog 2 (2 * N)
  by_contra h
  have hm (n : ℕ) (hn : n ≤ d) : y ∈ H.block n x := by
    induction n with
    | zero => exact hy
    | succ n ih =>
      have hp := ih (Nat.le_of_succ_le hn)
      apply (H.mem_block_succ n x y).mpr
      refine ⟨hp, Eq.symm (of_not_not (fun hne' => h ⟨n, ?_, hp, hne'⟩))⟩
      exact Nat.lt_of_lt_of_le hn (Nat.le_add_left d 1)
  have hd := hm d le_rfl
  have hl := Finset.one_lt_card.mpr ⟨x, H.mem_block d x, y, hd, hne⟩
  have hlt : 2 ^ d < 2 ^ d * (H.block d x).card := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hl
      (show 0 < 2 ^ d from Nat.pow_pos (by decide))
  exact hlt.not_ge ((H.block_bound d x y hne hd).trans
    (hc.trans (Nat.le_pow_clog (by decide) _)))

end Hierarchy

end GraphicMI
