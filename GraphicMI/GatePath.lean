module

public import GraphicMI.Placement
public import GraphicMI.Decode

/-! Recover exactly the path to the centroid by iterating parent pointers. -/

@[expose] public section
namespace GraphicMI.LGraph.TreeCuts.Placement

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : LGraph V E} {T : Finset E} {N : ℕ} {P : TreeCuts G T}
  (A : P.Placement N)

theorem above_data {g h : P.Site N} (ha : A.gates.Above g h) :
    h.level = g.level ∧ h.center = g.center ∧ h.label ∈ P.path g.child g.center := by
  induction ha with
  | here x => exact ⟨rfl,rfl,x.step.on_path⟩
  | @step x p z hu _ ih =>
    obtain ⟨hl,hx,hc⟩ := A.upwards hu
    refine ⟨ih.1.trans hl, ih.2.1.trans hc, ?_⟩
    have hm := ih.2.2
    rw [hx,hc] at hm
    rw [x.step.path_decomp x.step.on_path]
    exact Finset.mem_insert_of_mem hm

theorem above_of_mem (g : P.Site N) {i : E} (hi : i ∈ P.path g.child g.center) :
    ∃ h, A.gates.Above g h ∧ h.label = i := by
  rw [g.step.path_decomp g.step.on_path, Finset.mem_insert] at hi
  rcases hi with h | h
  · exact ⟨g,.here _,h.symm⟩
  cases hu : A.gates.up g with
  | none =>
    have he := ((P.locate_none _ _).mp hu).trans g.center_parent
    rw [he,P.path_self] at h
    exact (Finset.notMem_empty _ h).elim
  | some p =>
    obtain ⟨_,hx,hc⟩ := A.upwards hu
    have hs : P.dist p.child p.center < P.dist g.child g.center := by
      rw [hx,hc]
      exact g.step.dist_lt
    obtain ⟨z,ha,hz⟩ := above_of_mem p (i := i) (by rwa [hx,hc])
    exact ⟨z,.step hu ha,hz⟩
termination_by P.dist g.child g.center

theorem leg_data {e : E} {b : Bool} {g : P.Site N} (ha : A.gates.Leg e b g) :
    g.level = A.layer e ∧ g.center = A.center e ∧
      g.label ∈ P.path (Gates.endpoint G e b) (A.center e) := by
  obtain ⟨x,hx,hg⟩ := ha
  obtain ⟨hl,hy⟩ := P.locate_some hx
  obtain ⟨hl',hc,hm⟩ := A.above_data hg
  have he : x.center = A.center e := by rw [Site.center,hl,hy,A.center_eq]
  rw [hy,he] at hm
  exact ⟨hl'.trans hl, hc.trans he,hm⟩

theorem leg_iff (e i : E) (b : Bool) :
    i ∈ P.path (Gates.endpoint G e b) (A.center e) ↔
      ∃ g, A.gates.Leg e b g ∧ g.label = i := by
  constructor
  · intro hi
    cases h : A.gates.entry e b with
    | none =>
      have he := ((P.locate_none _ _).mp h).trans (A.center_eq e b)
      rw [he, P.path_self] at hi
      exact (Finset.notMem_empty _ hi).elim
    | some x =>
      obtain ⟨hl,hx⟩ := P.locate_some h
      obtain ⟨g,hg,he⟩ := A.above_of_mem x (i := i) (by
        rw [Site.center,hl,hx,A.center_eq]
        exact hi)
      exact ⟨g,⟨x,h,hg⟩,he⟩
  · rintro ⟨g,hg,rfl⟩
    exact (A.leg_data hg).2.2

theorem cover (e i : E) :
    i ∈ P.path (G.src e) (G.dst e) ↔
      ∃ b g, A.gates.Leg e b g ∧ g.label = i := by
  refine (P.path_split (A.conn e false) (A.conn e true) (A.split e) i).trans ?_
  exact ⟨fun h => h.elim (fun hi => ⟨false, (A.leg_iff _ _ false).mp hi⟩)
    (fun hi => ⟨true, (A.leg_iff _ _ true).mp hi⟩),
    by rintro ⟨b,hb⟩; cases b
       · exact Or.inl ((A.leg_iff _ _ false).mpr hb)
       · exact Or.inr ((A.leg_iff _ _ true).mpr hb)⟩

theorem side_eq {e : E} {b : Bool} {g : P.Site N} (h : A.gates.Leg e b g) :
    P.branch (A.center e) (P.far (A.center e) g.label) =
      P.branch (A.center e) (Gates.endpoint G e b) := by
  obtain ⟨_,hc,hm⟩ := A.leg_data h
  have hf : P.far (A.center e) g.label = g.child := by
    rw [← hc]; exact g.step.farther
  rw [hf]
  rw [P.path_comm] at hm
  apply P.branch_vertex (A.conn e b) hm g.step.child_incident
  rw [← hc]
  exact Ne.symm g.property

end GraphicMI.LGraph.TreeCuts.Placement
