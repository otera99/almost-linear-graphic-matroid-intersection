module

public import GraphicMI.Branch

/-! Rooting a tree at a vertex. Each local gate is indexed by a child
vertex. The unique parent edge reduces the path length by one. -/

@[expose] public section
namespace GraphicMI.LGraph.TreeCuts

variable {V E : Type*} {G : LGraph V E} {T : Finset E} (P : TreeCuts G T)

def dist (x c : V) := (P.path x c).card

structure Hop (c x : V) where
  edge : ↥T
  parent : V
  on_path : edge.val ∈ P.path x c
  ends : (G.src edge.val = x ∧ G.dst edge.val = parent) ∨
         (G.dst edge.val = x ∧ G.src edge.val = parent)

variable {x c : V}

theorem exists_hop (hj : G.Joined T x c) (hne : x ≠ c) : Nonempty (P.Hop c x) := by
  obtain ⟨i,hi,hx⟩ := P.first_edge hj hne
  let e : ↥T := ⟨i,(P.mem_path.mp hi).1⟩
  rcases hx with h | h
  · exact ⟨⟨e, G.dst i, hi, Or.inl ⟨h,rfl⟩⟩⟩
  · exact ⟨⟨e, G.src i, hi, Or.inr ⟨h,rfl⟩⟩⟩

noncomputable def hop (hj : G.Joined T x c) (hne : x ≠ c) : P.Hop c x :=
  Classical.choice (P.exists_hop hj hne)

def far (c : V) (i : E) : V :=
  if P.dist (G.src i) c < P.dist (G.dst i) c then G.dst i else G.src i

namespace Hop

variable {P} (s : P.Hop c x)

theorem child_incident : G.Incident x s.edge.val :=
  s.ends.imp And.left And.left

theorem parent_incident : G.Incident s.parent s.edge.val :=
  s.ends.symm.imp And.right And.right

theorem joined : G.Joined T x s.parent := by
  have h : G.Joined T (G.src s.edge.val) (G.dst s.edge.val) := .edge _ s.edge.property
  rcases s.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [h₁,h₂] at h
  · rw [h₁,h₂] at h
    exact h.symm

theorem edge_color : P.color s.edge.val x ≠ P.color s.edge.val s.parent := by
  have h := P.separates _ s.edge.property
  unfold Cross at h
  rcases s.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [h₁,h₂] at h
  · rw [h₁,h₂] at h
    exact Ne.symm h

theorem other_color {j : E} (hj : j ∈ T) (hn : j ≠ s.edge.val) :
    P.color j x = P.color j s.parent := by
  have h : P.color j (G.src s.edge.val) = P.color j (G.dst s.edge.val) :=
    not_not.mp (P.constant _ hj _ s.edge.property (Ne.symm hn))
  rcases s.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [h₁,h₂] at h
  · rw [h₁,h₂] at h
    exact h.symm

theorem shortens {y : V} (hy : s.edge.val ∈ P.path x y) :
    s.edge.val ∉ P.path s.parent y := by
  intro h
  have h₁ := (P.mem_path.mp hy).2
  have h₂ := (P.mem_path.mp h).2
  have h₃ := s.edge_color
  cases hx : P.color s.edge.val x <;> cases hp : P.color s.edge.val s.parent <;>
    cases hz : P.color s.edge.val y <;> simp_all

theorem path_decomp [DecidableEq E] {y : V} (hy : s.edge.val ∈ P.path x y) :
    P.path x y = insert s.edge.val (P.path s.parent y) := by
  ext j
  by_cases he : j = s.edge.val
  · subst j; simp [hy]
  simp only [Finset.mem_insert, he, false_or, mem_path]
  exact and_congr_right fun hj => by rw [s.other_color hj he]

theorem dist_shorter {y : V} (hy : s.edge.val ∈ P.path x y) :
    P.dist x y = P.dist s.parent y + 1 := by
  classical
  unfold dist
  rw [s.path_decomp hy, Finset.card_insert_of_notMem (s.shortens hy)]

theorem dist_lt : P.dist s.parent c < P.dist x c := by
  rw [s.dist_shorter s.on_path]
  exact Nat.lt_succ_self _

theorem dist_le (y : V) : P.dist s.parent y ≤ P.dist x y + 1 := by
  classical
  have h : P.path s.parent y ⊆ insert s.edge.val (P.path x y) := by
    intro j hj
    rw [Finset.mem_insert]
    by_cases he : j = s.edge.val
    · exact Or.inl he
    right
    obtain ⟨ht,hn⟩ := P.mem_path.mp hj
    exact P.mem_path.mpr ⟨ht, by rw [s.other_color ht he]; exact hn⟩
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

theorem farther : P.far c s.edge.val = x := by
  unfold far
  rcases s.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂, ite_eq_right (not_lt_of_ge s.dist_lt.le)]
  · rw [h₁,h₂, ite_eq_left s.dist_lt]

end Hop
end GraphicMI.LGraph.TreeCuts
