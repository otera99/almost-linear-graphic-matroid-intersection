module

public import GraphicMI.Centroid
public import GraphicMI.Gates
public import GraphicMI.PreprocessBasic

/-! The level of each input label and the finite set of all local gates. -/

@[expose] public section
namespace GraphicMI.LGraph.TreeCuts

variable {V E : Type*} {G : LGraph V E} {T : Finset E}
  [DecidableEq E] [Fintype V] (P : TreeCuts G T) {N : ℕ}

abbrev Level (N : ℕ) := Fin (1 + Nat.clog 2 (2 * N))

structure Placement (N : ℕ) where
  layer : E → Level N
  inside : ∀ e, G.dst e ∈ P.hierarchy.block (layer e) (G.src e)
  split : ∀ e, let c := P.hierarchy.root (layer e) (G.src e)
               P.branch c (G.src e) ≠ P.branch c (G.dst e)

theorem exists_placement (hl : G.Loopless) (hn : T.card ≤ N) :
    Nonempty (P.Placement N) := by
  have h (e : E) := (G.spans_iff _ _).mp (P.tree.2 e)
  have a (e : E) := P.hierarchy.separates (N := N) (G.src e) (G.dst e) (hl e)
    (P.mem_component.mpr (h e)) ((P.component_bound (h e) (hl e)).trans (Nat.mul_le_mul_left _ hn))
  choose n hn' ha using a
  exact ⟨⟨fun e => ⟨n e,hn' e⟩, fun e => (ha e).1, fun e => (ha e).2⟩⟩

noncomputable def placement (hl : G.Loopless) (hn : T.card ≤ N) : P.Placement N :=
  Classical.choice (P.exists_placement hl hn)

theorem root_joined (n : ℕ) (x : V) : G.Joined T x (P.hierarchy.root n x) :=
  Region.joined (P := P) (P.hierarchy.block_good n x)
    (P.hierarchy.mem_block n x) (P.hierarchy.root_mem n x)

/-- Gates indexed by level and noncentral vertex. -/
abbrev Site (N : ℕ) :=
  {q : Level N × V // q.2 ≠ P.hierarchy.root q.1 q.2}

namespace Site
variable {P} (g : P.Site N)

def level : Level N := g.val.1
def child : V := g.val.2
noncomputable def center : V := P.hierarchy.root g.level g.child
noncomputable def step : P.Hop g.center g.child :=
  P.hop (P.root_joined g.level g.child) g.property

noncomputable def label : E := g.step.edge.val

theorem root_of_incident {x : V} (h : G.Incident x g.label) :
    P.hierarchy.root g.level x = g.center := by
  have hr : P.Region (P.hierarchy.block g.level g.child) :=
    P.hierarchy.block_good _ _
  exact P.hierarchy.root_eq _ _ _ (hr.closed (P.hierarchy.mem_block _ _)
    (P.hierarchy.root_mem _ _) g.step.on_path h)

theorem center_parent : P.hierarchy.root g.level g.step.parent = g.center :=
  g.root_of_incident g.step.parent_incident

theorem unique {g h : P.Site N} (hl : g.level = h.level) (he : g.label = h.label) : g = h := by
  have hr := g.root_of_incident (x := G.src g.label) (.inl rfl)
  rw [hl,he,h.root_of_incident (.inl rfl)] at hr
  have hx : P.far g.center g.label = g.child := g.step.farther
  rw [← hr,he] at hx
  have hy : P.far h.center h.label = h.child := h.step.farther
  exact Subtype.ext (Prod.ext hl (hx.symm.trans hy))

end Site

variable [DecidableEq V]

theorem gate_bound (N : ℕ) :
    Fintype.card (P.Site N) ≤ (1 + Nat.clog 2 (2 * N)) * T.card := by
  let f (g : P.Site N) : Level N × ↥T := (g.level, g.step.edge)
  have hf : Function.Injective f := by
    intro g h he
    have hl := congrArg Prod.fst he
    have he' := congrArg (fun p : Level N × ↥T => p.2.val) he
    exact Site.unique hl he'
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Level, Fintype.card_fin, Fintype.card_coe] using h

noncomputable def locate (n : Level N) (x : V) : Option (P.Site N) :=
  if h : x ≠ P.hierarchy.root n x then some ⟨(n,x),h⟩ else none

theorem locate_none (n : Level N) (x : V) :
    P.locate n x = none ↔ x = P.hierarchy.root n x := by
  simp [locate]

theorem locate_some {n : Level N} {x : V} {g : P.Site N} (h : P.locate n x = some g) :
    g.level = n ∧ g.child = x := by
  unfold locate at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl,rfl⟩
  · contradiction

namespace Placement

variable {P} (A : P.Placement N)

noncomputable def center (e : E) := P.hierarchy.root (A.layer e) (G.src e)

omit [DecidableEq V] in
theorem center_eq (e : E) (b : Bool) :
    P.hierarchy.root (A.layer e) (Gates.endpoint G e b) = A.center e := by
  cases b
  · rfl
  · exact P.hierarchy.root_eq _ _ _ (A.inside e)

omit [DecidableEq V] in
theorem conn (e : E) (b : Bool) : G.Joined T (A.center e) (Gates.endpoint G e b) :=
  (A.center_eq e b) ▸ (P.root_joined (A.layer e) (Gates.endpoint G e b)).symm

noncomputable def gates : Gates E ↥T (P.Site N) where
  entry e b := P.locate (A.layer e) (Gates.endpoint G e b)
  up g := P.locate g.level g.step.parent
  exit g := g.step.edge

theorem upwards {g p : P.Site N} (h : A.gates.up g = some p) :
    p.level = g.level ∧ p.child = g.step.parent ∧ p.center = g.center := by
  obtain ⟨hl,hx⟩ := P.locate_some h
  exact ⟨hl,hx, by rw [Site.center,hl,hx,g.center_parent]⟩

noncomputable def realization : A.gates.Realization G where
  edge := Subtype.val
  child := Site.child
  root := Site.center
  depth g := P.dist g.child g.center
  center := A.center
  start e b := by
    dsimp only [gates]
    split
    next h => exact ((P.locate_none _ _).mp h).trans (A.center_eq _ _)
    next g h =>
      obtain ⟨hl,hx⟩ := P.locate_some h
      exact ⟨hx.symm, by rw [Site.center,hl,hx,A.center_eq]⟩
  upward g p h := by
    obtain ⟨_,hx,hc⟩ := A.upwards h
    exact ⟨hc, by rw [hx,hc]; exact g.step.dist_lt⟩
  endpoints g := by
    have hp : (A.gates.up g).elim g.center Site.child = g.step.parent := by
      cases h : A.gates.up g with
      | none => exact (((P.locate_none _ _).mp h).trans g.center_parent).symm
      | some p => exact (A.upwards h).2.1
    dsimp only
    rw [hp]
    exact g.step.ends

end Placement
end GraphicMI.LGraph.TreeCuts
