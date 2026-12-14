module

public import GraphicMI.CouplingBasic
public import GraphicMI.Graph
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# The network of §5.1

O indexes the shared outputs and D the local gates, one per noncentral
vertex of a region. An absent connector is a zero-capacity arc to the sink.
It has no effect on flows or cuts. This keeps all arc types independent
of the chosen forest and the particular arrangement of parent pointers.
-/

@[expose] public section

namespace GraphicMI

structure Gates (E O D : Type*) where
  entry : E → Bool → Option D
  up : D → Option D
  exit : D → O

namespace Gates

variable {E O D V : Type*} (N : Gates E O D)

abbrev Node (E O D : Type*) := Unit ⊕ E ⊕ O ⊕ (D × Bool)
abbrev Connector (E D : Type*) := E × Bool ⊕ D × Bool
abbrev Arc (E O D : Type*) := (O ⊕ D) ⊕ Connector E D

def sink : Node E O D := .inl ()
def input (e : E) : Node E O D := .inr (.inl e)
def output (o : O) : Node E O D := .inr (.inr (.inl o))
def gate (g : D) (b : Bool) : Node E O D := .inr (.inr (.inr (g,b)))

def fromNode : Arc E O D → Node E O D
  | .inl (.inl o) => output o
  | .inl (.inr g) => gate g false
  | .inr (.inl (e,_)) => input e
  | .inr (.inr (g,_)) => gate g true

def target : Connector E D → Option (Node E O D)
  | .inl (e,b) => (N.entry e b).map (fun g => gate g false)
  | .inr (g,false) => some (output (N.exit g))
  | .inr (g,true) => (N.up g).map (fun p => gate p false)

def toNode : Arc E O D → Node E O D
  | .inl (.inl _) => sink
  | .inl (.inr g) => gate g true
  | .inr a => (N.target a).getD sink

/-- d = 1 for §5. For §7 we scale the gates and outputs to capacity d. -/
def capacity (d M : ℕ) : Arc E O D → ℕ
  | .inl _ => d
  | .inr a => if (N.target a).isSome then M else 0

def network (d M : ℕ) : RoutingNetwork E (Node E O D) (Arc E O D) :=
  ⟨fromNode, N.toNode, N.capacity d M, input, sink⟩

def endpoint (G : LGraph V E) (e : E) (b : Bool) : V :=
  if b then G.dst e else G.src e

/-- Local facts needed for the cut lemma. A parent step stays in the same
region and moves strictly closer to the root. Labels may share endpoints. -/
structure Realization (G : LGraph V E) where
  edge : O → E
  child : D → V
  root : D → V
  depth : D → ℕ
  center : E → V
  start : ∀ e b, match N.entry e b with
    | none => endpoint G e b = center e
    | some g => endpoint G e b = child g ∧ root g = center e
  upward : ∀ g p, N.up g = some p → root p = root g ∧ depth p < depth g
  endpoints : ∀ g, let f := edge (N.exit g)
                   let parent := (N.up g).elim (root g) child
                   (G.src f = child g ∧ G.dst f = parent) ∨
                   (G.dst f = child g ∧ G.src f = parent)

variable [Fintype E] [Fintype O] [Fintype D]

theorem node_count : Fintype.card (Node E O D) =
    1 + Fintype.card E + Fintype.card O + 2 * Fintype.card D := by
  simp only [Node, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool]
  omega

theorem arc_count : Fintype.card (Arc E O D) =
    Fintype.card O + 3 * Fintype.card D + 2 * Fintype.card E := by
  simp only [Arc, Connector, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

variable [DecidableEq E] [DecidableEq O] [DecidableEq D]

/-- The set of unit arc indices crossing a cut. -/
noncomputable def crossing (S : Finset (Node E O D)) : Finset (O ⊕ D) := by
  classical
  exact Finset.univ.filter fun a : O ⊕ D =>
    (fromNode (.inl a) : Node E O D) ∈ S ∧ N.toNode (.inl a) ∉ S

omit [Fintype E] [DecidableEq E] [DecidableEq O] [DecidableEq D] in
theorem mem_crossing (S : Finset (Node E O D)) (a : O ⊕ D) :
    a ∈ N.crossing S ↔ fromNode (.inl a) ∈ S ∧ N.toNode (.inl a) ∉ S := by
  classical
  simp [crossing]

def Closed (S : Finset (Node E O D)) : Prop :=
  ∀ a : Connector E D, fromNode (.inr a) ∈ S → ∀ v, N.target a = some v → v ∈ S

theorem small_cut {S : Finset (Node E O D)} {d M : ℕ}
    (h : MaxFlow.cut fromNode N.toNode (N.capacity d M) S < M) : N.Closed S := by
  intro a ha v hv
  by_contra hn
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun b => if fromNode b ∈ S ∧ N.toNode b ∉ S then N.capacity d M b else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Sum.inr a))
  have hb : M ≤ MaxFlow.cut fromNode N.toNode (N.capacity d M) S := by
    apply le_trans _ hle
    simp [toNode, hv, ha, hn, capacity]
  exact (not_lt_of_ge hb) h

theorem crossing_le_cut (S : Finset (Node E O D)) (d M : ℕ) :
    (N.crossing S).card * d ≤ MaxFlow.cut fromNode N.toNode (N.capacity d M) S := by
  unfold MaxFlow.cut
  rw [Fintype.sum_sum_type]
  apply le_add_right
  change _ ≤ ∑ a : O ⊕ D, if fromNode (.inl a) ∈ S ∧ N.toNode (.inl a) ∉ S then d else 0
  calc
    _ = ∑ _a ∈ N.crossing S, d := by simp
    _ = ∑ a ∈ N.crossing S, if fromNode (.inl a) ∈ S ∧ N.toNode (.inl a) ∉ S then d else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [(N.mem_crossing S a).mp ha]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Gates
end GraphicMI
