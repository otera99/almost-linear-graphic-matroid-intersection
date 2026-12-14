module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Labelled multigraphs

A set of edges is a forest precisely when each edge is the only one
crossing some cut. The connectivity formulation below also applies to
loops, parallel edges and isolated vertices. No ordering of vertices is used.
-/

@[expose] public section

namespace GraphicMI

structure LGraph (V E : Type*) where
  src : E → V
  dst : E → V

namespace LGraph

variable {V E A : Type*} (G : LGraph V E)

/-- Undirected reachability using just the labels in S. -/
inductive Joined (S : Finset E) : V → V → Prop
  | refl (x : V) : Joined S x x
  | edge (e : E) (he : e ∈ S) : Joined S (G.src e) (G.dst e)
  | symm {x y} : Joined S x y → Joined S y x
  | trans {x y z} : Joined S x y → Joined S y z → Joined S x z

def Cross (c : V → Bool) (e : E) : Prop := c (G.src e) ≠ c (G.dst e)

def Spans (S : Finset E) (e : E) : Prop :=
  ∀ c : V → Bool, (∀ i ∈ S, ¬ G.Cross c i) → ¬ G.Cross c e

def Forest (S : Finset E) : Prop :=
  ∀ e ∈ S, ∃ c : V → Bool, G.Cross c e ∧ ∀ i ∈ S, i ≠ e → ¬ G.Cross c i

def SpanningForest (S : Finset E) : Prop :=
  G.Forest S ∧ ∀ e, G.Spans S e

theorem joined_iff {S : Finset E} {x y : V} :
    G.Joined S x y ↔ ∀ c : V → Bool, (∀ i ∈ S, ¬ G.Cross c i) → c x = c y := by
  classical
  constructor
  · intro h c hc
    induction h with
    | refl => rfl
    | edge e he => exact not_not.mp (hc e he)
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  · intro h
    let c (v : V) := decide (G.Joined S x v)
    have hconst : ∀ i ∈ S, ¬ G.Cross c i := by
      intro i hi
      have hiff : G.Joined S x (G.src i) ↔ G.Joined S x (G.dst i) :=
        ⟨fun h' => h'.trans (.edge i hi), fun h' => h'.trans (.symm (.edge i hi))⟩
      have : c (G.src i) = c (G.dst i) := by simp [c, hiff]
      exact fun hne => hne this
    have heq := h c hconst
    simpa [c, Joined.refl] using heq

theorem spans_iff (S : Finset E) (e : E) :
    G.Spans S e ↔ G.Joined S (G.src e) (G.dst e) := by
  rw [joined_iff]
  simp only [Spans, Cross, ne_eq, not_not]

theorem forest_iff [DecidableEq E] (S : Finset E) :
    G.Forest S ↔ ∀ e ∈ S, ¬ G.Joined (S.erase e) (G.src e) (G.dst e) := by
  constructor
  · intro h e he hj
    obtain ⟨c, hce, hc⟩ := h e he
    exact hce ((G.joined_iff.mp hj) c fun i hi =>
      hc i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)
  · intro h e he
    have hn := mt (G.spans_iff (S.erase e) e).mp (h e he)
    unfold Spans at hn
    obtain ⟨c, h'⟩ := not_forall.mp hn
    obtain ⟨hc, hce⟩ := Classical.not_imp.mp h'
    exact ⟨c, not_not.mp hce, fun i hi hne => hc i (Finset.mem_erase.mpr ⟨hne, hi⟩)⟩

theorem Forest.mono {G : LGraph V E} {S T : Finset E} (h : G.Forest T) (hst : S ⊆ T) :
    G.Forest S := by
  intro e he
  obtain ⟨c, hce, hc⟩ := h e (hst he)
  exact ⟨c, hce, fun i hi => hc i (hst hi)⟩

/-- The cut obtained by flipping the colors on a second cut. -/
theorem cross_xor (c d : V → Bool) (e : E) :
    G.Cross (fun x => xor (c x) (d x)) e ↔ ¬ (G.Cross c e ↔ G.Cross d e) := by
  simp only [Cross]
  cases c (G.src e) <;> cases c (G.dst e) <;>
    cases d (G.src e) <;> cases d (G.dst e) <;> decide

/-- Every subset of a forest is the trace of a cut on that forest. -/
theorem realize {S X : Finset E} (h : G.Forest S) (hx : X ⊆ S) :
    ∃ c, ∀ i ∈ S, G.Cross c i ↔ i ∈ X := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp [Cross]⟩
  | @insert e X he ih =>
    obtain ⟨d, hde, hd⟩ := h e (hx (Finset.mem_insert_self e X))
    obtain ⟨c, hc⟩ := ih (Finset.subset_insert _ _ |>.trans hx)
    refine ⟨fun v => xor (c v) (d v), ?_⟩
    intro i hi
    rw [cross_xor, hc i hi]
    by_cases hei : i = e
    · subst i; simp [he, hde]
    · simp [hd i hi hei, hei]

/-- A forest spanned by the edges of another graph H has at most
as many edges as H. Restriction to H distinguishes all cut patterns on S. -/
theorem card_le_of_cuts {S : Finset E} (h : G.Forest S)
    (H : LGraph V A) (T : Finset A)
    (hdom : ∀ c : V → Bool, (∀ a ∈ T, ¬ H.Cross c a) → ∀ e ∈ S, ¬ G.Cross c e) :
    S.card ≤ T.card := by
  classical
  have hreal : ∀ X : Finset E, ∃ c, X ⊆ S → ∀ i ∈ S, G.Cross c i ↔ i ∈ X := by
    intro X
    by_cases hx : X ⊆ S
    · obtain ⟨c, hc⟩ := G.realize h hx
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => false, fun hs => (hx hs).elim⟩
  choose c hc using hreal
  let pat (X : Finset E) := T.filter fun a => H.Cross (c X) a
  have hinj : Set.InjOn pat (S.powerset : Set (Finset E)) := by
    intro X hx Y hy hxy
    have hX := Finset.mem_powerset.mp hx
    have hY := Finset.mem_powerset.mp hy
    have hzero : ∀ a ∈ T, ¬ H.Cross (fun v => xor (c X v) (c Y v)) a := by
      intro a ha
      rw [cross_xor, not_not]
      have : a ∈ pat X ↔ a ∈ pat Y := by rw [hxy]
      simpa [pat, ha] using this
    ext i
    by_cases hi : i ∈ S
    · have hd := hdom _ hzero i hi
      rwa [cross_xor, not_not, hc X hX i hi, hc Y hY i hi] at hd
    · exact ⟨fun hx' => (hi (hX hx')).elim, fun hy' => (hi (hY hy')).elim⟩
  have hb : S.powerset.card ≤ T.powerset.card :=
    Finset.card_le_card_of_injOn pat
      (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hinj
  rw [Finset.card_powerset, Finset.card_powerset] at hb
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hb

/-- Graphic rank via maximum forest size. -/
noncomputable def rank (J : Finset E) : ℕ := by
  classical
  exact J.powerset.sup fun S => if G.Forest S then S.card else 0

theorem rank_le {J : Finset E} {k : ℕ}
    (h : ∀ S ⊆ J, G.Forest S → S.card ≤ k) : G.rank J ≤ k := by
  classical
  refine Finset.sup_le fun S hS => ?_
  split
  · exact h S (Finset.mem_powerset.mp hS) ‹G.Forest S›
  · exact Nat.zero_le _

theorem rank_forest {J : Finset E} (hj : G.Forest J) : G.rank J = J.card := by
  classical
  refine le_antisymm (G.rank_le (fun _ hs _ => Finset.card_le_card hs)) ?_
  unfold rank
  exact (le_of_eq (ite_eq_left hj).symm).trans (Finset.le_sup
    (f := fun S => if G.Forest S then S.card else 0) (Finset.mem_powerset.mpr (Finset.Subset.refl J)))

end LGraph
end GraphicMI
