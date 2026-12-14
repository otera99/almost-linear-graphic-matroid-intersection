module

public import GraphicMI.CentroidSelector

/-!
# Routing layouts for arbitrary centroid selectors

This variant of the §5 network uses the first separating layer and
accepts arbitrary injective branch identifiers. The sparse gate keys
are precisely the pairs (layer, noncentral vertex). The construction
is independent of the fixed reference hierarchy in `Placement`.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {N : ℕ}
  [Fintype V] [DecidableEq V] [DecidableEq E] (P : TreeCuts G T)

structure Arrangement (N : ℕ) where
  selector : Selector G T
  layer : E → Level N
  inside : ∀ e, G.dst e ∈ (selector.hierarchy P).block (layer e) (G.src e)
  split : ∀ e, let c := (selector.hierarchy P).root (layer e) (G.src e)
               P.branch c (G.src e) ≠ P.branch c (G.dst e)

namespace Selector

variable (s : Selector G T)

noncomputable def arrange (hl : G.Loopless) (hn : T.card ≤ N) : P.Arrangement N := by
  let H := s.hierarchy P
  let test (e : E) (i : Level N) := decide
    (P.branch (H.root i (G.src e)) (G.src e) ≠ P.branch (H.root i (G.dst e)) (G.dst e))
  let first (e : E) := ((List.finRange _).find? (test e)).getD ⟨0, by omega⟩
  have spec (e : E) : G.dst e ∈ H.block (first e) (G.src e) ∧
      P.branch (H.root (first e) (G.src e)) (G.src e) ≠
        P.branch (H.root (first e) (G.src e)) (G.dst e) := by
    have he := (G.spans_iff _ _).mp (P.tree.2 e)
    obtain ⟨j, hj, hm, hd⟩ := H.separates (N := N) (G.src e) (G.dst e) (hl e)
      (P.mem_component.mpr he) ((P.component_bound he (hl e)).trans (Nat.mul_le_mul_left _ hn))
    let i : Level N := ⟨j,hj⟩
    have prev (u : Level N) (hu : u.val < j) : test e u = false := by
      obtain ⟨hmem,hb⟩ := (H.mem_block_succ _ _ _).mp (H.block_subset hu _ hm)
      unfold test
      rw [H.root_eq _ _ _ hmem]
      exact decide_eq_false (not_not.mpr hb.symm)
    have hf : (List.finRange _).find? (test e) = some i := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨decide_eq_true ?_, j, by simp [hj], by simp [i], ?_⟩
      · rw [show H.root i (G.dst e) = _ from H.root_eq _ _ _ hm]
        exact hd
      · intro k hk
        rw [prev _ (by simp [hk])]
        rfl
    unfold first
    rw [hf]
    exact ⟨hm,hd⟩
  exact ⟨s, first, fun e => (spec e).1, fun e => (spec e).2⟩

end Selector

namespace Arrangement

variable {P} (A : P.Arrangement N)

noncomputable def H := A.selector.hierarchy P

abbrev Gate := {q : Level N × V // q.2 ≠ A.H.root q.1 q.2}

namespace Gate

variable {A} (g : A.Gate)

noncomputable def root : V := A.H.root g.val.1 g.val.2
noncomputable def hop : P.Hop g.root g.val.2 :=
  P.hop (A.selector.root_joined P g.val.1 g.val.2) g.property
noncomputable def edge : E := g.hop.edge.val

theorem same {x : V} (hx : G.Incident x g.edge) : A.H.root g.val.1 x = g.root := by
  have hu : P.Region (A.H.block g.val.1 g.val.2) := A.H.block_good _ _
  exact A.H.root_eq _ _ _ (hu.closed (A.H.mem_block _ _) (A.H.root_mem _ _) g.hop.on_path hx)

theorem parent : A.H.root g.val.1 g.hop.parent = g.root := g.same g.hop.parent_incident

theorem unique {g h : A.Gate} (hi : g.val.1 = h.val.1) (he : g.edge = h.edge) : g = h := by
  have hr := g.same (x := G.src g.edge) (.inl rfl)
  rw [hi, he, h.same (.inl rfl)] at hr
  have hx : P.far g.root g.edge = g.val.2 := g.hop.farther
  rw [← hr,he] at hx
  exact Subtype.ext (Prod.ext hi (hx.symm.trans h.hop.farther))

end Gate

theorem gate_bound : Fintype.card A.Gate ≤ (1 + Nat.clog 2 (2*N)) * T.card := by
  let f (g : A.Gate) : Level N × ↥T := (g.val.1, g.hop.edge)
  have hf : Function.Injective f := by
    intro g h e
    have hi := congrArg Prod.fst e
    have he := congrArg (fun p : Level N × ↥T => p.2.val) e
    exact Gate.unique hi he
  simpa only [Fintype.card_prod, Level, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

noncomputable def locate (i : Level N) (x : V) : Option A.Gate :=
  if hx : x ≠ A.H.root i x then some ⟨(i,x),hx⟩ else none

theorem none_iff (i : Level N) (x : V) : A.locate i x = none ↔ x = A.H.root i x := by
  simp [locate]

theorem some_eq {i : Level N} {x : V} {g : A.Gate} (h : A.locate i x = some g) :
    g.val.1 = i ∧ g.val.2 = x := by
  unfold locate at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl,rfl⟩
  · contradiction

noncomputable def center (e : E) := A.H.root (A.layer e) (G.src e)

theorem root_eq (e : E) (b : Bool) :
    A.H.root (A.layer e) (Gates.endpoint G e b) = A.center e := by
  cases b
  · rfl
  · exact A.H.root_eq _ _ _ (A.inside e)

theorem conn (e : E) (b : Bool) : G.Joined T (A.center e) (Gates.endpoint G e b) :=
  (A.root_eq e b) ▸ (A.selector.root_joined P (A.layer e) (Gates.endpoint G e b)).symm

noncomputable def gates : Gates E ↥T A.Gate where
  entry e b := A.locate (A.layer e) (Gates.endpoint G e b)
  up g := A.locate g.val.1 g.hop.parent
  exit g := g.hop.edge

theorem up {g p : A.Gate} (h : A.gates.up g = some p) :
    p.val.1 = g.val.1 ∧ p.val.2 = g.hop.parent ∧ p.root = g.root := by
  obtain ⟨hi,hx⟩ := A.some_eq h
  exact ⟨hi,hx, by rw [Gate.root,hi,hx,g.parent]⟩

noncomputable def realization : A.gates.Realization G where
  edge := Subtype.val
  child g := g.val.2
  root := Gate.root
  depth g := P.dist g.val.2 g.root
  center := A.center
  start e b := by
    dsimp only [gates]
    split
    next h => exact ((A.none_iff _ _).mp h).trans (A.root_eq _ _)
    next g h =>
      obtain ⟨hi,hx⟩ := A.some_eq h
      exact ⟨hx.symm, by rw [Gate.root,hi,hx,A.root_eq]⟩
  upward g p h := by
    obtain ⟨_,hx,hr⟩ := A.up h
    exact ⟨hr, by rw [hx,hr]; exact g.hop.dist_lt⟩
  endpoints g := by
    have hp : (A.gates.up g).elim g.root (fun p => p.val.2) = g.hop.parent := by
      cases h : A.gates.up g with
      | none => exact (((A.none_iff _ _).mp h).trans g.parent).symm
      | some p => exact (A.up h).2.1
    dsimp only
    rw [hp]
    exact g.hop.ends

theorem above {g h : A.Gate} (ha : A.gates.Above g h) :
    h.val.1 = g.val.1 ∧ h.root = g.root ∧ h.edge ∈ P.path g.val.2 g.root := by
  induction ha with
  | here x => exact ⟨rfl,rfl,x.hop.on_path⟩
  | @step x p z hu _ ih =>
    obtain ⟨hi,hx,hr⟩ := A.up hu
    refine ⟨ih.1.trans hi, ih.2.1.trans hr, ?_⟩
    have hm := ih.2.2
    rw [hx,hr] at hm
    rw [x.hop.path_decomp x.hop.on_path]
    exact Finset.mem_insert_of_mem hm

theorem above_of_mem (g : A.Gate) {i : E} (hi : i ∈ P.path g.val.2 g.root) :
    ∃ h, A.gates.Above g h ∧ h.edge = i := by
  rw [g.hop.path_decomp g.hop.on_path, Finset.mem_insert] at hi
  rcases hi with h | h
  · exact ⟨g,.here _,h.symm⟩
  cases hu : A.gates.up g with
  | none =>
    have he := ((A.none_iff _ _).mp hu).trans g.parent
    rw [he,P.path_self] at h
    exact (Finset.notMem_empty _ h).elim
  | some p =>
    obtain ⟨_,hx,hr⟩ := A.up hu
    have hs : P.dist p.val.2 p.root < P.dist g.val.2 g.root := by
      rw [hx,hr]
      exact g.hop.dist_lt
    obtain ⟨z,ha,hz⟩ := above_of_mem p (i := i) (by rwa [hx,hr])
    exact ⟨z,.step hu ha,hz⟩
termination_by P.dist g.val.2 g.root

theorem leg {e : E} {b : Bool} {g : A.Gate} (ha : A.gates.Leg e b g) :
    g.val.1 = A.layer e ∧ g.root = A.center e ∧
      g.edge ∈ P.path (Gates.endpoint G e b) (A.center e) := by
  obtain ⟨x,hx,hg⟩ := ha
  obtain ⟨hi,hy⟩ := A.some_eq hx
  obtain ⟨hi',hr,hm⟩ := A.above hg
  have he : x.root = A.center e := by rw [Gate.root,hi,hy,A.root_eq]
  rw [hy,he] at hm
  exact ⟨hi'.trans hi, hr.trans he,hm⟩

theorem cover (e i : E) :
    i ∈ P.path (G.src e) (G.dst e) ↔ ∃ b g, A.gates.Leg e b g ∧ g.edge = i := by
  have eq (b : Bool) : i ∈ P.path (Gates.endpoint G e b) (A.center e) ↔
      ∃ g, A.gates.Leg e b g ∧ g.edge = i := by
    constructor
    · intro hi
      cases h : A.gates.entry e b with
      | none =>
        have he := ((A.none_iff _ _).mp h).trans (A.root_eq e b)
        rw [he, P.path_self] at hi
        exact (Finset.notMem_empty _ hi).elim
      | some x =>
        obtain ⟨hl,hx⟩ := A.some_eq h
        obtain ⟨g,hg,he⟩ := A.above_of_mem x (i := i) (by
          rw [Gate.root,hl,hx,A.root_eq]
          exact hi)
        exact ⟨g,⟨x,h,hg⟩,he⟩
    · rintro ⟨g,hg,rfl⟩
      exact (A.leg hg).2.2
  refine (P.path_split (A.conn e false) (A.conn e true) (A.split e) i).trans ?_
  rw [eq,eq]
  exact ⟨fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩),
    by rintro ⟨b,hb⟩; cases b
       · exact Or.inl hb
       · exact Or.inr hb⟩

/-- A branch order can be selected separately for every constructed
network. Only injectivity is needed for correctness. -/
noncomputable def layout (num : Option E ↪ ℕ) :
    Gates.Layout (Level N × V) A.realization T (classBudget N) where
  region e := (A.layer e,A.center e)
  level r := r.1.val
  side e b := num (P.branch (A.center e) (Gates.endpoint G e b))
  branch r i := num (P.branch r.2 (P.far r.2 i))
  depth r i := P.dist (P.far r.2 i) r.2
  path e := P.path (G.src e) (G.dst e)
  edge_inj := Subtype.val_injective
  different e := num.injective.ne (A.split e)
  levels e := (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (A.layer e).isLt)).trans
    (classBudget_lower N)
  paths := P.fundamental
  cover := A.cover
  local_data e b g hg := by
    have hf : P.far (A.center e) g.edge = g.val.2 := by
      rw [← (A.leg hg).2.1]
      exact g.hop.farther
    constructor
    · apply congrArg num
      change P.branch (A.center e) (P.far (A.center e) g.edge) = _
      rw [hf]
      have hm := (A.leg hg).2.2
      rw [P.path_comm] at hm
      apply P.branch_vertex (A.conn e b) hm g.hop.child_incident
      rw [← (A.leg hg).2.1]
      exact Ne.symm g.property
    · change P.dist (P.far (A.center e) g.edge) (A.center e) = P.dist g.val.2 g.root
      rw [hf, (A.leg hg).2.1]
  unique e i b a g h hg hh hl he := by
    have hl' : A.layer e = A.layer i := Fin.ext hl
    obtain ⟨hge,hgc,_⟩ := A.leg hg
    obtain ⟨hhi,hhc,_⟩ := A.leg hh
    have heq : g = h := Gate.unique (hge.trans (hl'.trans hhi.symm)) he
    subst h
    exact ⟨Prod.ext hl' (hgc.symm.trans hhc),rfl⟩

end Arrangement

end GraphicMI.LGraph.TreeCuts
