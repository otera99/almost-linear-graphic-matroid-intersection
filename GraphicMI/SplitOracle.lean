module

public import GraphicMI.Blocks
public import GraphicMI.Risk
import Mathlib.Tactic.Ring

/-! What Algorithm 3 uses about a split. In particular, when a packable
child receives unit profits, every tape covers the entire child request.
Even a nonlegal answer has the requisite objective value. -/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E Ω : Type*} [DecidableEq E] {G : LGraph V E} {S : Finset E}
  {K M k A : ℕ} {a : E → ℤ}

structure SplitAnswer (G : LGraph V E) (S : Finset E) (k : ℕ) (a : E → ℤ) where
  left : Finset E
  right : Finset E
  disjoint : Disjoint left right
  inside : left ∪ right ⊆ S
  dominates : ∀ I ⊆ S, G.Packing k I →
    (∑ e ∈ I, a e) ≤ ∑ e ∈ left ∪ right, a e

namespace SplitAnswer

def Legal (Z : G.SplitAnswer S k a) : Prop :=
  G.Packing (k / 2) Z.left ∧ G.Packing (k - k / 2) Z.right

theorem full (Z : G.SplitAnswer S k (fun _ => 1)) (h : G.Packing k S) :
    Z.left ∪ Z.right = S := by
  have he := Z.dominates S (Finset.Subset.refl _) h
  apply Finset.eq_of_subset_of_card_le Z.inside
  simpa using he

/-- Accept only after building both indexed forest lists. -/
def join (Z : G.SplitAnswer S k a)
    (L : Option (G.Blocks (k / 2) Z.left)) (R : Option (G.Blocks (k - k / 2) Z.right)) :
    Option (G.Blocks k (Z.left ∪ Z.right)) :=
  L.bind fun l => R.map fun r => l.append r Z.disjoint (by omega) rfl

theorem join_none (Z : G.SplitAnswer S k a)
    (L : Option (G.Blocks (k / 2) Z.left)) (R : Option (G.Blocks (k - k / 2) Z.right)) :
    Z.join L R = none ↔ L = none ∨ R = none := by
  cases L <;> cases R <;> simp [join]

end SplitAnswer

/-- k is the current budget, K the original maximum. M is the inverse
per-split failure bound. The same finite space may supply all requests
within a depth. -/
structure SplitOracle (G : LGraph V E) (Ω : Type*) [Fintype Ω] (K M A : ℕ) where
  call : ∀ (S : Finset E) (k : ℕ), 2 ≤ k → k ≤ K → ∀ a : E → ℤ, Ω → G.SplitAnswer S k a
  failures : ∀ S k h hk a, (∀ e, a e ≤ (A : ℤ)) →
    Risk M 1 (fun ω => ¬ (call S k h hk a ω).Legal)

namespace SplitOracle

variable [Fintype Ω] (Q : G.SplitOracle Ω K M A)

open Classical in
noncomputable def atLeaf (G : LGraph V E) (k : ℕ) (S : Finset E) :
    Option (G.Blocks k S) :=
  if h : k = 1 ∧ G.Forest S then some (h.1.symm ▸ Blocks.leaf h.2) else none

theorem atLeaf_ok (hk : k = 1) (hs : G.Packing k S) :
    atLeaf G k S ≠ none := by
  classical
  subst k
  simp [atLeaf,packing_one_iff.mp hs]

/-- Return none whenever the split failed to cover the requested labels. -/
def assemble (Z : G.SplitAnswer S k a) (L : Option (G.Blocks (k / 2) Z.left))
    (R : Option (G.Blocks (k - k / 2) Z.right)) : Option (G.Blocks k S) :=
  if h : Z.left ∪ Z.right = S then (Z.join L R).map (fun b => h ▸ b) else none

theorem assemble_none (Z : G.SplitAnswer S k a) (he : Z.left ∪ Z.right = S)
    (L : Option (G.Blocks (k / 2) Z.left))
    (R : Option (G.Blocks (k - k / 2) Z.right)) :
    assemble Z L R = none ↔ L = none ∨ R = none := by
  rw [assemble, dite_eq_left he, Option.map_eq_none_iff, Z.join_none]

/-- Structural recursion on the allowed height. A child consumes the tail
of the depth-indexed randomness. Its sibling uses the same tail. -/
noncomputable def descend : (n : ℕ) → (S : Finset E) → (k : ℕ) →
    (Fin n → Ω) → Option (G.Blocks k S)
  | 0, S, k, _ => atLeaf G k S
  | n + 1, S, k, τ =>
    if h : 2 ≤ k ∧ k ≤ K then
      let Z := Q.call S k h.1 h.2 (fun _ => 1) (τ 0)
      assemble Z (descend n Z.left (k / 2) (Fin.tail τ))
        (descend n Z.right (k - k / 2) (Fin.tail τ))
    else atLeaf G k S

end SplitOracle
end GraphicMI.LGraph
