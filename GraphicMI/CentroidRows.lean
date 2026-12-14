module

public import GraphicMI.CentroidIncidence

/-!
# Building the gate records of one region

A second traversal starts at the centroid. In discovery order each
noncentral vertex reads its parent's record, identifies its own incoming
tree edge by searching its own incidence list, and writes one record.
The central vertex is assigned no record. The branch of a child is its
own edge if its parent is the center, otherwise the parent's branch.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts

variable {V E : Type*} {G : LGraph V E} {T : Finset E}
  {U W : Finset V} {r : V} {es : List (V × V)}

theorem Order.joined [DecidableEq V] (h : Order G T r U es) {x : V} (hx : x ∈ U) :
    G.Joined T r x := by
  induction h generalizing x with
  | initial =>
    rw [Finset.mem_singleton.mp hx]
    exact .refl _
  | @attach Y l a b h ha hb link ih =>
    rcases Finset.mem_insert.mp hx with he | hm
    · subst x
      obtain ⟨e, he, ends⟩ := link
      have hj : G.Joined T (G.src e) (G.dst e) := .edge _ he
      apply (ih ha).trans
      rcases ends with ⟨h₁, h₂⟩ | ⟨h₁,h₂⟩
      · rwa [h₁,h₂] at hj
      · rw [h₁,h₂] at hj
        exact hj.symm
    · exact ih hm

namespace Search.Indexed

/-- One record per noncentral vertex. -/
structure Row (V E : Type*) where
  parent : V
  label : E
  branch : E
  depth : ℕ

variable (P : TreeCuts G T)

structure Present (r y : V) (t : Row V E) : Prop where
  ne : y ≠ r
  edge : t.label ∈ P.path y r
  ends : (G.src t.label = y ∧ G.dst t.label = t.parent) ∨
    (G.dst t.label = y ∧ G.src t.label = t.parent)
  branch : P.branch r y = some t.branch
  depth : t.depth = P.dist y r

def Correct (r y : V) : Option (Row V E) → Prop
  | none => r = y
  | some t => Present P r y t

def inheritRow (x : V) (e : E) (t : Option (Row V E)) : Row V E :=
  ⟨x, e, (t.map Row.branch).getD e, (t.map Row.depth).getD 0 + 1⟩

variable [DecidableEq V]

private theorem inherit_spec (h : Order G T r U es) {x y : V} (hx : x ∈ U) (hy : y ∉ U)
    {e : E} (he : e ∈ T) (ends : (G.src e = y ∧ G.dst e = x) ∨ (G.dst e = y ∧ G.src e = x))
    {t : Option (Row V E)} (ht : Correct P r x t) :
    Present P r y (inheritRow x e t) := by
  have hn : y ≠ r := by rintro rfl; exact hy h.root
  have link : G.Adjacent T x y := ⟨e, he, ends.symm.imp And.symm id⟩
  have hd := P.leaf_dist h hx hy link r h.root
  have hxy : P.color e x ≠ P.color e y := by
    have sep := P.separates e he
    unfold Cross at sep
    rcases ends with ⟨p,q⟩ | ⟨p,q⟩
    · rw [p,q] at sep
      exact sep.symm
    · rwa [p,q] at sep
  have hedge : e ∈ P.path y r := by
    by_contra hm
    have hyc : P.color e y = P.color e r :=
      by_contra (fun hc => hm (P.mem_path.mpr ⟨he,hc⟩))
    have hxyr : P.color e x ≠ P.color e r := by rwa [← hyc]
    let s : P.Hop y x := ⟨⟨e,he⟩, y, P.mem_path.mpr ⟨he,hxy⟩,
      ends.symm.imp And.symm And.symm⟩
    have hbad : P.dist x r = P.dist y r + 1 := s.dist_shorter (P.mem_path.mpr ⟨he,hxyr⟩)
    omega
  have hj := (h.attach hx hy link).joined (Finset.mem_insert_self _ _)
  have hr : e ∈ P.path r y := by rw [P.path_comm]; exact hedge
  refine ⟨hn, hedge, ends, ?_, ?_⟩
  · cases t with
    | none =>
      change r = x at ht
      subst x
      exact (P.branch_iff hj).mpr ⟨hr, ends.symm.imp And.right And.right⟩
    | some z =>
      change Present P r x z at ht
      have hinc : G.Incident x e := ends.symm.imp And.right And.right
      exact (P.branch_vertex hj hr hinc ht.ne.symm).symm.trans ht.branch
  · cases t with
    | none =>
      change r = x at ht
      subst x
      rw [hd]
      simp [inheritRow, dist]
    | some z =>
      change Present P r x z at ht
      simp [inheritRow, hd, ht.depth]

variable {n : ℕ} (slot : V → Option (Fin n)) (inc : V → List (V × E))

def assign (t : Vector (Option (Row V E)) n) (p : V × V) : Vector (Option (Row V E)) n :=
  match edgeTo inc p.2 p.1 with
  | none => t
  | some e => put slot t p.2 (some (inheritRow p.1 e (get slot none t p.1)))

def fill (t : Vector (Option (Row V E)) n) (r : V) (es : List (V × V)) :
    Vector (Option (Row V E)) n :=
  es.reverse.foldl (assign slot inc) (put slot t r none)

/-- The result is correct throughout the region and untouched outside. -/
theorem fill_spec (hs : Numbering slot W) (hi : Labelled G T inc)
    (h : Order G T r U es) (hu : U ⊆ W) (t : Vector (Option (Row V E)) n) :
    let z := get slot none (fill slot inc t r es)
    (∀ x ∈ U, Correct P r x (z x)) ∧ ∀ x ∉ U, z x = get slot none t x := by
  induction h with
  | initial =>
    have hr := hu (Finset.mem_singleton_self _)
    simp only [fill, List.reverse_nil, List.foldl_nil, get_put slot hs _ _ hr,
      Finset.mem_singleton]
    constructor
    · intro x hx
      subst x
      rw [Function.update_self]
      exact rfl
    · exact fun _ hn => Function.update_of_ne hn _ _
  | @attach Y l x y h hx hy link ih =>
    have hyw := hu (Finset.mem_insert_self _ _)
    obtain ⟨hprev, hout⟩ := ih (fun _ hm => hu (Finset.mem_insert_of_mem hm))
    obtain ⟨e, he, hxy, ends⟩ := edgeTo_spec hi link
    have hstep : fill slot inc t r ((x,y) :: l) =
        put slot (fill slot inc t r l) y
          (some (inheritRow x e (get slot none (fill slot inc t r l) x))) := by
      unfold fill
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, assign]
      simp only [hxy]
    rw [hstep, get_put slot hs _ _ hyw]
    constructor
    · intro v hv
      rcases Finset.mem_insert.mp hv with hv | hm
      · subst v
        rw [Function.update_self]
        exact inherit_spec P h hx hy he ends (hprev x hx)
      · rw [Function.update_of_ne (show v ≠ y by rintro rfl; contradiction)]
        exact hprev v hm
    · intro v hn
      rw [Finset.mem_insert, not_or] at hn
      rw [Function.update_of_ne hn.1]
      exact hout v hn.2

end Search.Indexed
end GraphicMI.LGraph.TreeCuts
