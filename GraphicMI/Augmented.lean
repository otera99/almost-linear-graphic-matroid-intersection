module

public import GraphicMI.Residual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Option

/-!
# Lemma 31, constructing the augmented transshipment

For p vertices, the extra source supplies p units and each original
vertex consumes one. We keep zero-capacity arcs disabled instead of
renumbering the residual graph after their deletion.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

variable {V A : Type*}

def Sends [Fintype A] [DecidableEq V] (N : CostNetwork V A) (d : V → ℤ) (g : A → ℕ) :=
  (∀ a, g a ≤ N.cap a) ∧ ∀ v, MaxFlow.balance N.tail N.head g v = d v

def Best [Fintype A] [DecidableEq V] (N : CostNetwork V A) (d : V → ℤ) (g : A → ℕ) :=
  N.Sends d g ∧ ∀ f, N.Sends d f → N.value g ≤ N.value f

variable (N : CostNetwork V A)

/-- The unit-capacity version has the same potential inequalities. -/
def unitCap : CostNetwork V A := { N with cap := fun a => min (N.cap a) 1 }

variable [Fintype V]

def augmented : CostNetwork (Option V) (A ⊕ V) where
  tail := Sum.elim (some ∘ N.tail) (fun _ => none)
  head := Sum.elim (some ∘ N.head) some
  cost := Sum.elim N.cost (fun _ => 0)
  cap := Sum.elim (fun a => Fintype.card V * N.unitCap.cap a) (fun _ => Fintype.card V)

def supply (V : Type*) [Fintype V] : Option V → ℤ
  | none => Fintype.card V
  | some _ => -1

def withSource (π : V → ℤ) : Option V → ℤ
  | none => 0
  | some v => π v

variable [Fintype A] [DecidableEq V]

private theorem delivery_lift {x : V} {f : A → ℕ} (hf : N.unitCap.Delivers x f) :
    ∃ g : A ⊕ V → ℕ,
      (∀ i, g i ≤ Sum.elim N.unitCap.cap (fun _ => 1) i) ∧
      (∀ v, MaxFlow.balance N.augmented.tail N.augmented.head g v =
        if v = none then 1 else if v = some x then -1 else 0) ∧
      N.augmented.value g = N.value f := by
  let c (v : V) := MaxFlow.balance N.tail N.head f v + (if x = v then 1 else 0)
  have hc : ∀ v, 0 ≤ c v := hf.2
  have hsum : ∑ v, c v = 1 := by
    unfold c
    rw [Finset.sum_add_distrib, MaxFlow.balance_sum]
    simp
  let g : A ⊕ V → ℕ := Sum.elim f (fun v => (c v).toNat)
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro (a | v)
    · exact hf.1 a
    · have hle := Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ v)
      rw [hsum] at hle
      change (c v).toNat ≤ 1
      omega
  · rintro (_ | v)
    · simpa [MaxFlow.balance, Fintype.sum_sum_type, augmented, g, Int.toNat_of_nonneg (hc _)]
        using hsum
    · have equ : MaxFlow.balance N.augmented.tail N.augmented.head g (some v) =
          MaxFlow.balance N.tail N.head f v - c v := by
        simp [MaxFlow.balance, Fintype.sum_sum_type, augmented, g, Int.toNat_of_nonneg (hc _),
          sub_eq_add_neg]
      rw [equ]
      unfold c
      by_cases h : x = v <;> simp [h, Ne.symm, eq_comm]
  · simp [value, Fintype.sum_sum_type, augmented, g]

theorem augmented_optimum_value
    (h : ∀ g, N.Circulation g → 0 ≤ N.value g) :
    ∃ π : V → ℤ, N.Potential π ∧ (∀ v, π v ≤ 0) ∧
      ∃ g, N.augmented.Sends (supply V) g ∧ N.augmented.value g = ∑ v, π v := by
  have hn : ∀ g, N.unitCap.Circulation g → 0 ≤ N.unitCap.value g :=
    fun g hg => h g ⟨fun a => (hg.1 a).trans (min_le_left _ _), hg.2⟩
  obtain ⟨π, hπ, hneg, hf⟩ := N.unitCap.exists_delivery_potential hn
  choose f hdel hval using hf
  have hπ' : N.Potential π := by
    intro a ha
    exact hπ a (lt_min ha zero_lt_one)
  choose g hcap hbal hcost using fun x => N.delivery_lift (hdel x)
  refine ⟨π, hπ', hneg, fun a => ∑ x, g x a, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have le := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hcap x i)
    cases i <;> simpa [augmented] using le
  · intro v
    have hb : MaxFlow.balance N.augmented.tail N.augmented.head (fun a => ∑ x, g x a) v =
        ∑ x, MaxFlow.balance N.augmented.tail N.augmented.head (g x) v := by
      unfold MaxFlow.balance
      rw [Finset.sum_comm (s := Finset.univ (α := V))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_sub_distrib]
      split_ifs <;> simp
    rw [hb]
    cases v <;> simp [hbal, supply]
  · have eq (x : V) : N.augmented.value (g x) = π x := (hcost x).trans (hval x)
    simp only [← eq, value, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_comm

end GraphicMI.CostNetwork
