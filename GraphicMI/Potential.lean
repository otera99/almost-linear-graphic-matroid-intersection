module

public import GraphicMI.CouplingBasic
public import GraphicMI.ResidualCycle
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Integral shortest-path potentials on a finite capacitated network

Assume all integral circulations have nonnegative cost. For each vertex
x, minimize the cost of delivering at most one unit to x, starting
anywhere. Break ties by the total flow. No arc out of x can carry positive
flow, since otherwise a circulation could be removed. Appending any
positive-capacity arc out of x now proves the potential inequality.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

variable {V A : Type*} (N : CostNetwork V A)

def Potential (π : V → ℤ) : Prop :=
  ∀ a, 0 < N.cap a → π (N.head a) ≤ π (N.tail a) + N.cost a

variable [Fintype A] [DecidableEq V]

def Delivers (x : V) (f : A → ℕ) : Prop :=
  (∀ a, f a ≤ N.cap a) ∧
    ∀ v, 0 ≤ MaxFlow.balance N.tail N.head f v + (if x = v then 1 else 0)

private theorem least_delivery (x : V) :
    ∃ f, N.Delivers x f ∧
      (∀ g, N.Delivers x g → N.value f ≤ N.value g) ∧
      ∀ g, N.Delivers x g → N.value g ≤ N.value f → (∑ a, f a) ≤ ∑ a, g a := by
  classical
  let Box := ∀ a, Fin (N.cap a + 1)
  let flow (u : Box) (a : A) := (u a).val
  let S := Finset.univ.filter (fun u : Box => N.Delivers x (flow u))
  let zero : Box := fun _ => ⟨0, Nat.succ_pos _⟩
  have hz : zero ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Nat.zero_le _, fun v => ?_⟩
    simp [MaxFlow.balance, flow, zero]
    split <;> decide
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image (fun t => N.value (flow t)) ⟨zero, hz⟩
  let T := S.filter fun t => N.value (flow t) ≤ N.value (flow u)
  obtain ⟨t, ht, hsmall⟩ := T.exists_min_image (fun t => ∑ a, flow t a)
    ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩⟩
  obtain ⟨htS, htu⟩ := Finset.mem_filter.mp ht
  refine ⟨flow t, (Finset.mem_filter.mp htS).2, ?_, ?_⟩
  · intro g hg
    let z : Box := fun a => ⟨g a, Nat.lt_succ_of_le (hg.1 a)⟩
    exact htu.trans (hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
  · intro g hg hle
    let z : Box := fun a => ⟨g a, Nat.lt_succ_of_le (hg.1 a)⟩
    exact hsmall z (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hle.trans htu⟩)

theorem exists_delivery_potential [Fintype V] (h : ∀ g, N.Circulation g → 0 ≤ N.value g) :
    ∃ π : V → ℤ, N.Potential π ∧ (∀ x, π x ≤ 0) ∧
      ∀ x, ∃ f, N.Delivers x f ∧ N.value f = π x := by
  classical
  choose f hf hmin hsmall using N.least_delivery
  have empty (a : A) : f (N.tail a) a = 0 := by
    let x := N.tail a
    let F := f x
    by_contra hne
    have out (v : V) (hv : x ≠ v) : 0 ≤ MaxFlow.balance N.tail N.head F v := by
      simpa only [ite_eq_right hv, add_zero] using (hf x).2 v
    obtain ⟨g, hsub, hbal, ha⟩ := MaxFlow.cycle_from_outflow N.tail N.head F a out
      (Nat.pos_of_ne_zero hne)
    have hcost := h g ⟨fun i => (hsub i).trans ((hf x).1 i), hbal⟩
    let G (i : A) := F i - g i
    have hg : N.Delivers x G := by
      refine ⟨fun i => (Nat.sub_le _ _).trans ((hf x).1 i), ?_⟩
      intro v
      have eq : MaxFlow.balance N.tail N.head G v =
          MaxFlow.balance N.tail N.head F v - MaxFlow.balance N.tail N.head g v := by
        unfold MaxFlow.balance
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hsub i
        unfold G
        split_ifs <;> omega
      rw [eq, hbal, sub_zero]
      exact (hf x).2 v
    have hle : N.value G ≤ N.value F := by
      have eq : N.value G = N.value F - N.value g := by
        unfold value
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show G i = F i - g i from rfl, Nat.cast_sub (hsub i), mul_sub]
      rw [eq]
      exact sub_le_self _ hcost
    have hlt : (∑ i, G i) < ∑ i, F i :=
      Finset.sum_lt_sum (fun _ _ => Nat.sub_le _ _)
        ⟨a, Finset.mem_univ _, Nat.sub_lt (ha.trans_le (hsub a)) ha⟩
    exact (Nat.not_le_of_lt hlt) (hsmall x G hg hle)
  have hneg (x : V) : N.value (f x) ≤ 0 := by
    have hd : N.Delivers x (fun _ => 0) := by
      refine ⟨fun _ => Nat.zero_le _, fun v => ?_⟩
      simp [MaxFlow.balance]
      split <;> decide
    simpa [value] using hmin x _ hd
  refine ⟨fun x => N.value (f x), ?_, hneg, fun x => ⟨f x, hf x, rfl⟩⟩
  intro a ha
  let F := f (N.tail a)
  let g := Function.update F a 1
  have h0 : F a = 0 := empty a
  have hg : N.Delivers (N.head a) g := by
    constructor
    · intro i
      by_cases hi : i = a
      · subst i
        simpa [g] using (show 1 ≤ N.cap a from ha)
      · simpa [g, F, Function.update_of_ne hi] using (hf (N.tail a)).1 i
    · intro v
      have hv := (hf (N.tail a)).2 v
      have := MaxFlow.balance_change N.tail N.head F a 1 v
      rw [h0] at this
      unfold g F at *
      split_ifs at hv this ⊢ <;> omega
  refine (hmin _ g hg).trans_eq ?_
  change N.value g = N.value F + N.cost a
  rw [← sub_eq_iff_eq_add']
  unfold value
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp [g, h0]
  · intro i _ hi
    simp [g, hi]
  · simp

theorem exists_potential [Fintype V] (h : ∀ g, N.Circulation g → 0 ≤ N.value g) :
    ∃ π : V → ℤ, N.Potential π := by
  obtain ⟨π, hπ, _⟩ := N.exists_delivery_potential h
  exact ⟨π, hπ⟩

end GraphicMI.CostNetwork
