module

public import GraphicMI.MaxFlow

/-! Finite arc-indexed routing and minimum-cost circulation problems. -/

@[expose] public section

namespace GraphicMI

variable {E V A : Type*}

/-- Each label has a specified input vertex. Several labels may share an input. -/
structure RoutingNetwork (E V A : Type*) where
  tail : A → V
  head : A → V
  cap : A → ℕ
  input : E → V
  sink : V

namespace RoutingNetwork

variable [Fintype A] [DecidableEq V]

/-- Each label in F contributes one unit of supply at its input vertex. -/
def Routes (N : RoutingNetwork E V A) (F : Finset E) (f : A → ℕ) : Prop :=
  (∀ a, f a ≤ N.cap a) ∧ ∀ v, MaxFlow.balance N.tail N.head f v =
    ((F.filter fun e => N.input e = v).card : ℤ) - (if N.sink = v then (F.card : ℤ) else 0)

def Routable (N : RoutingNetwork E V A) (F : Finset E) : Prop :=
  ∃ f, N.Routes F f

theorem routable_iff_cuts [Fintype V] (N : RoutingNetwork E V A) (F : Finset E) :
    N.Routable F ↔ ∀ S : Finset V, N.sink ∉ S →
      (F.filter fun e => N.input e ∈ S).card ≤ MaxFlow.cut N.tail N.head N.cap S :=
  MaxFlow.route_iff_cuts N.tail N.head N.cap N.input F N.sink

theorem Routable.subset [Fintype V] {N : RoutingNetwork E V A} {F J : Finset E}
    (h : N.Routable F) (hJ : J ⊆ F) : N.Routable J := by
  apply (routable_iff_cuts N J).mpr
  intro S ht
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hJ)).trans
    ((routable_iff_cuts N F).mp h S ht)

end RoutingNetwork

/-- Directed multigraph with nonnegative integer capacities, zero lower bounds
and signed integer costs. -/
structure CostNetwork (V A : Type*) where
  tail : A → V
  head : A → V
  cap : A → ℕ
  cost : A → ℤ

namespace CostNetwork

variable [Fintype A]

def value (N : CostNetwork V A) (g : A → ℕ) : ℤ := ∑ a, N.cost a * g a

variable [DecidableEq V]

def Circulation (N : CostNetwork V A) (g : A → ℕ) : Prop :=
  (∀ a, g a ≤ N.cap a) ∧ ∀ v, MaxFlow.balance N.tail N.head g v = 0

def Minimizes (N : CostNetwork V A) (g : A → ℕ) : Prop :=
  N.Circulation g ∧ ∀ h, N.Circulation h → N.value g ≤ N.value h

theorem zero_circulation (N : CostNetwork V A) : N.Circulation (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _, fun _ => by simp [MaxFlow.balance]⟩

end CostNetwork

end GraphicMI
