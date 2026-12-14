module

public import GraphicMI.CentroidVector

/-! Store each tree incidence with its edge label, so extracting the
parent edge in a discovery order needs only the child's own list. -/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E : Type*} {G : LGraph V E} {T : Finset E} {U : Finset V}
  {m : ℕ} (slot : V → Option (Fin m))

def addLabel (t : Vector (List (V × E)) m) (x y : V) (e : E) :=
  put slot t x ((y,e) :: get slot [] t x)

def labelled (G : LGraph V E) (es : List E) : Vector (List (V × E)) m :=
  es.reverse.foldl (fun t e =>
    addLabel slot (addLabel slot t (G.src e) (G.dst e) e) (G.dst e) (G.src e) e)
    (Vector.replicate m [])

variable [DecidableEq V]

private theorem label_eq (hs : Numbering slot U) (t : Vector (List (V × E)) m)
    {x : V} (hx : x ∈ U) (y : V) (e : E) :
    get slot [] (addLabel slot t x y e) = Function.update (get slot [] t) x
      ((y,e) :: get slot [] t x) := get_put slot hs _ _ hx _

theorem labelled_spec (hs : Numbering slot U) (es : List E)
    (he : ∀ e ∈ es, G.src e ∈ U ∧ G.dst e ∈ U) (y x : V) (i : E) :
    (x,i) ∈ get slot [] (labelled slot G es) y ↔
      i ∈ es ∧ ((G.src i = y ∧ G.dst i = x) ∨ (G.src i = x ∧ G.dst i = y)) := by
  unfold labelled
  rw [List.foldl_reverse]
  induction es with
  | nil => simp [get_replicate]
  | cons e es ih =>
    obtain ⟨hx, hy⟩ := he e (List.mem_cons_self ..)
    specialize ih (fun i hi => he i (List.mem_cons_of_mem _ hi))
    rw [List.foldr_cons, label_eq slot hs _ hy, label_eq slot hs _ hx]
    by_cases ha : y = G.src e <;> by_cases hb : y = G.dst e <;>
      simp only [Function.update_apply, List.mem_cons] at * <;> grind

theorem labelled_neighbors (hs : Numbering slot U) (es : List E)
    (he : ∀ e ∈ es, G.src e ∈ U ∧ G.dst e ∈ U) (y : V) :
    (get slot [] (labelled slot G es) y).map Prod.fst = build G es y := by
  unfold labelled build
  rw [List.foldl_reverse, List.foldl_reverse]
  induction es with
  | nil => simp [get_replicate]
  | cons e es ih =>
    obtain ⟨hx, hy⟩ := he e (List.mem_cons_self ..)
    specialize ih (fun i hi => he i (List.mem_cons_of_mem _ hi))
    rw [List.foldr_cons, List.foldr_cons, label_eq slot hs _ hy, label_eq slot hs _ hx]
    unfold prepend at ih ⊢
    simp only [Function.update_apply] at ih ⊢
    split_ifs <;> simp_all

def Labelled (G : LGraph V E) (T : Finset E) (inc : V → List (V × E)) : Prop :=
  ∀ y x i, (x,i) ∈ inc y ↔ i ∈ T ∧
    ((G.src i = y ∧ G.dst i = x) ∨ (G.src i = x ∧ G.dst i = y))

theorem labelled_correct (hs : Numbering slot (endpoints G T)) :
    Labelled G T (get slot [] (labelled slot G T.toList)) ∧
      (∀ x, (get slot [] (labelled slot G T.toList) x).map Prod.fst = build G T.toList x) := by
  have he : ∀ e ∈ T.toList, G.src e ∈ endpoints G T ∧ G.dst e ∈ endpoints G T := by
    intro e he
    have ht := Finset.mem_toList.mp he
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
  exact ⟨fun x y i => by rw [labelled_spec slot hs T.toList he, Finset.mem_toList],
    labelled_neighbors slot hs T.toList he⟩

def edgeTo (inc : V → List (V × E)) (y x : V) : Option E :=
  ((inc y).find? (fun a => decide (a.1 = x))).map Prod.snd

theorem edgeTo_spec {inc : V → List (V × E)} (hc : Labelled G T inc)
    {x y : V} (link : G.Adjacent T x y) :
    ∃ e ∈ T, edgeTo inc y x = some e ∧
      ((G.src e = y ∧ G.dst e = x) ∨ (G.dst e = y ∧ G.src e = x)) := by
  unfold edgeTo
  cases hh : (inc y).find? (fun a => decide (a.1 = x)) with
  | none =>
    obtain ⟨e, he, ends⟩ := link
    have hm := (hc y x e).mpr ⟨he, ends.symm⟩
    exact (List.find?_eq_none.mp hh (x,e) hm (by simp)).elim
  | some p =>
    rcases p with ⟨v,e⟩
    have ht := List.find?_some hh
    have hv : v = x := of_decide_eq_true ht
    subst v
    obtain ⟨he, ends⟩ := (hc _ _ _).mp (List.mem_of_find?_eq_some hh)
    exact ⟨e, he, rfl, ends.imp id And.symm⟩

end GraphicMI.LGraph.TreeCuts.Search.Indexed
