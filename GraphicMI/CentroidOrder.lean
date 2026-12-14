module

public import GraphicMI.TreeStep
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Two-pass distance sums on a subtree

An order records discoveries as parent-child pairs, with the latest
discovery first. Contracting the first child into the parent preserves
every remaining distance sum up to a common additive constant. Thus the
second pass can reroot all sums using one subtraction per edge.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E : Type*} {G : LGraph V E} {T : Finset E}

def Adjacent (G : LGraph V E) (T : Finset E) (x y : V) : Prop :=
  ∃ e ∈ T, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

theorem Adjacent.symm {x y : V} (h : G.Adjacent T x y) : G.Adjacent T y x := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

namespace TreeCuts

variable [DecidableEq V] {r : V} {U : Finset V} {es : List (V × V)}

/-- A reversed discovery order. -/
inductive Order (G : LGraph V E) (T : Finset E) (r : V) :
    Finset V → List (V × V) → Prop where
  | initial : Order G T r {r} []
  | attach {U es x y} : Order G T r U es → x ∈ U → y ∉ U → G.Adjacent T x y →
      Order G T r (insert y U) ((x,y) :: es)

theorem Order.root (h : Order G T r U es) : r ∈ U := by
  induction h with
  | initial => simp
  | attach _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem Order.length (h : Order G T r U es) : es.length + 1 = U.card := by
  induction h with
  | initial => simp
  | attach _ _ hy _ ih => simp only [List.length_cons, Finset.card_insert_of_notMem hy, ih]

variable (P : TreeCuts G T)

private theorem color_order (h : Order G T r U es) (e : E) (he : e ∈ T)
    (hne : G.src e ∉ U ∨ G.dst e ∉ U) (z : V) (hz : z ∈ U) :
    P.color e z = P.color e r := by
  induction h generalizing z with
  | initial =>
    rw [Finset.mem_singleton.mp hz]
  | @attach W l a b h ha hb link ih =>
    have hne' : G.src e ∉ W ∨ G.dst e ∉ W := by
      simp only [Finset.mem_insert] at hne
      grind
    rcases Finset.mem_insert.mp hz with rfl | hm
    · obtain ⟨i, hi, ends⟩ := link
      have hne : i ≠ e := by
        intro heq
        subst i
        simp only [Finset.mem_insert] at *
        grind
      have hc : P.color e (G.src i) = P.color e (G.dst i) :=
        not_not.mp (P.constant e he i hi hne)
      apply Eq.trans _ (ih hne' a ha)
      rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂] at hc
        exact hc.symm
      · rwa [h₁,h₂] at hc
    · exact ih hne' _ hm

omit [DecidableEq V] in
theorem dist_comm (x y : V) : P.dist x y = P.dist y x := by
  unfold dist
  rw [path_comm]

theorem leaf_dist (h : Order G T r U es) {x y : V} (hx : x ∈ U) (hy : y ∉ U)
    (link : G.Adjacent T x y) (z : V) (hz : z ∈ U) :
    P.dist y z = P.dist x z + 1 := by
  obtain ⟨i, hi, ends⟩ := link
  have hn : G.src i ∉ U ∨ G.dst i ∉ U := by
    rcases ends with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h, hy]
  have hc : P.color i z = P.color i x :=
    (P.color_order h i hi hn z hz).trans (P.color_order h i hi hn x hx).symm
  have hxy : P.color i y ≠ P.color i x := by
    have hsep := P.separates i hi
    unfold Cross at hsep
    rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂] at hsep
      exact hsep.symm
    · rwa [h₁,h₂] at hsep
  let s : P.Hop x y := ⟨⟨i,hi⟩, x, P.mem_path.mpr ⟨hi,hxy⟩, ends.symm.imp id And.symm⟩
  exact s.dist_shorter (P.mem_path.mpr ⟨hi, by rw [hc]; exact hxy⟩)

/-- Transfer the child's weight to its parent. The child's cell is left
in place because it stores the completed subtree mass. -/
def transfer (w : V → ℤ) (x y : V) := Function.update w x (w x + w y)

def collect (es : List (V × V)) (w : V → ℤ) : V → ℤ :=
  es.foldl (fun z e => transfer z e.1 e.2) w

def reroot (total : ℤ) (size : V → ℤ) (es : List (V × V)) : V → ℤ :=
  es.reverse.foldl (fun z e => Function.update z e.2 (z e.1 + total - 2 * size e.2))
    (fun _ => 0)

theorem collect_outside (h : Order G T r U es) (w : V → ℤ) {v : V} (hv : v ∉ U) :
    collect es w v = w v := by
  induction h generalizing w with
  | initial => rfl
  | @attach W l x y _ hx _ _ ih =>
    have hn : v ≠ x := by intro eq; exact hv (Finset.mem_insert_of_mem (eq ▸ hx))
    change collect l (transfer w x y) v = w v
    rw [ih _ (fun h => hv (Finset.mem_insert_of_mem h)), transfer, Function.update_of_ne hn]

def totalDist (U : Finset V) (w : V → ℤ) (x : V) : ℤ :=
  ∑ v ∈ U, w v * P.dist x v

private theorem transfer_sum (w f : V → ℤ) {x : V} (hx : x ∈ U) (y : V) :
    (∑ v ∈ U, transfer w x y v * f v) = (∑ v ∈ U, w v * f v) + w y * f x := by
  calc
    _ = ∑ v ∈ U, (w v * f v + if x = v then w y * f x else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v = x
      · subst v
        simp [transfer, add_mul]
      · simp [transfer, Function.update_of_ne h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx]

private theorem transfer_mass (w : V → ℤ) {x y : V} (hx : x ∈ U) (hy : y ∉ U) :
    (∑ v ∈ U, transfer w x y v) = ∑ v ∈ insert y U, w v := by
  rw [Finset.sum_insert hy, add_comm]
  simpa using transfer_sum w (fun _ => 1) hx y

private theorem transfer_dist (h : Order G T r U es) (w : V → ℤ)
    {x y : V} (hx : x ∈ U) (hy : y ∉ U) (link : G.Adjacent T x y) {z : V} (hz : z ∈ U) :
    P.totalDist (insert y U) w z = P.totalDist U (transfer w x y) z + w y := by
  unfold totalDist
  rw [Finset.sum_insert hy, transfer_sum w (fun v => (P.dist z v : ℤ)) hx y,
    P.dist_comm z y, P.leaf_dist h hx hy link z hz, P.dist_comm x z]
  push_cast
  ring

private theorem reroot_dist (h : Order G T r U es) (w : V → ℤ)
    {x y : V} (hx : x ∈ U) (hy : y ∉ U) (link : G.Adjacent T x y) :
    P.totalDist (insert y U) w y = P.totalDist (insert y U) w x +
      (∑ v ∈ insert y U, w v) - 2 * w y := by
  have hsum : (∑ v ∈ U, w v * (P.dist y v : ℤ)) =
      (∑ v ∈ U, w v * P.dist x v) + ∑ v ∈ U, w v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [P.leaf_dist h hx hy link v hv, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hxy : P.dist x y = 1 := by
    rw [P.dist_comm, P.leaf_dist h hx hy link x hx]
    simp [dist]
  unfold totalDist
  rw [Finset.sum_insert hy, Finset.sum_insert hy, Finset.sum_insert hy, hsum, hxy]
  simp only [dist, path_self, Finset.card_empty, Nat.cast_zero, Nat.cast_one]
  ring

theorem reroot_spec (h : Order G T r U es) (w : V → ℤ) (v : V) (hv : v ∈ U) :
    reroot (∑ x ∈ U, w x) (collect es w) es v =
      P.totalDist U w v - P.totalDist U w r := by
  induction h generalizing w v with
  | initial =>
    rw [Finset.mem_singleton.mp hv, sub_self]
    rfl
  | @attach W l x y h hx hy link ih =>
    let w' := transfer w x y
    have hm := transfer_mass w hx hy
    have prev (z : V) (hz : z ∈ W) :
        reroot (∑ a ∈ insert y W, w a) (collect l w') l z =
          P.totalDist (insert y W) w z - P.totalDist (insert y W) w r := by
      rw [← hm, ih w' z hz, P.transfer_dist h w hx hy link hz, P.transfer_dist h w hx hy link h.root]
      unfold w'
      ring
    have hne : y ≠ x := fun heq => hy (heq ▸ hx)
    have hc : collect l w' y = w y := by
      rw [collect_outside h w' hy]
      exact Function.update_of_ne hne _ _
    have step (z : V) :
        reroot (∑ a ∈ insert y W, w a) (collect ((x, y) :: l) w) ((x, y) :: l) z =
          Function.update (reroot (∑ a ∈ insert y W, w a) (collect l w') l) y
            (reroot (∑ a ∈ insert y W, w a) (collect l w') l x +
              (∑ a ∈ insert y W, w a) - 2 * collect l w' y) z := by
      simp only [reroot, collect, w', List.foldl_cons, List.reverse_cons, List.foldl_append,
        List.foldl_nil]
    rw [step]
    rcases Finset.mem_insert.mp hv with heq | hv'
    · rw [heq, Function.update_self, prev x hx, hc, P.reroot_dist h w hx hy link]
      ring
    · have hn : v ≠ y := fun heq => hy (heq ▸ hv')
      rw [Function.update_of_ne hn, prev v hv']

def best (score : V → ℤ) (r : V) (es : List (V × V)) : V :=
  es.reverse.foldl (fun a e => if score e.2 < score a then e.2 else a) r

theorem best_spec (h : Order G T r U es) (score : V → ℤ) :
    best score r es ∈ U ∧ ∀ v ∈ U, score (best score r es) ≤ score v := by
  induction h with
  | initial => simp [best]
  | @attach W l x y h hx hy link ih =>
    have eq : best score r ((x,y) :: l) =
        if score y < score (best score r l) then y else best score r l := by
      simp [best]
    rw [eq]
    split
    · refine ⟨Finset.mem_insert_self _ _, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hold
      · exact le_rfl
      · exact le_trans (le_of_lt ‹_›) (ih.2 v hold)
    · refine ⟨Finset.mem_insert_of_mem ih.1, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hold
      · exact le_of_not_gt ‹_›
      · exact ih.2 v hold

/-- Compute distance scores relative to the traversal root. Each pass
is a linear fold over the recorded parent-child pairs. -/
def selectMedian (r : V) (es : List (V × V)) : V :=
  let sz := collect es (fun _ => 1)
  let cost := reroot (es.length + 1) sz es
  best cost r es

theorem selectMedian_spec (h : Order G T r U es) :
    selectMedian r es ∈ U ∧ ∀ v ∈ U,
      (∑ x ∈ U, P.dist (selectMedian r es) x) ≤ ∑ x ∈ U, P.dist v x := by
  let cost := reroot ((es.length : ℤ) + 1) (collect es (fun _ => 1)) es
  have heq (v : V) (hv : v ∈ U) :
      cost v = (∑ x ∈ U, (P.dist v x : ℤ)) - ∑ x ∈ U, (P.dist r x : ℤ) := by
    have ht := P.reroot_spec h (fun _ => 1) v hv
    simpa [cost, totalDist, ← h.length] using ht
  have hb := best_spec h cost
  refine ⟨hb.1, fun v hv => ?_⟩
  have hh := hb.2 v hv
  rw [heq _ hb.1, heq v hv, sub_le_sub_iff_right] at hh
  change (∑ x ∈ U, P.dist (best cost r es) x) ≤ _
  exact_mod_cast hh

end TreeCuts
end GraphicMI.LGraph
