module

public import GraphicMI.CentroidCounts
public import Mathlib.Data.Fintype.EquivFin

/-!
# Region-local arrays for centroid search

A region's membership table returns either an index into its local
buffers, or no index for outside vertices. It can be reused for the
membership tests in the incidence walk. The three temporary buffers
have length equal to the region size, even on disconnected input.
-/

@[expose] public section

namespace GraphicMI.LGraph.TreeCuts.Search.Indexed

variable {V E X : Type*} {G : LGraph V E} {T : Finset E}
  {U : Finset V} {n : ℕ} (slot : V → Option (Fin n))

structure Numbering (U : Finset V) : Prop where
  mem : ∀ v, (slot v).isSome = true ↔ v ∈ U
  unique : ∀ {v w i}, slot v = some i → slot w = some i → v = w

open Classical in
noncomputable def numbering (U : Finset V) (v : V) : Option (Fin U.card) :=
  if hv : v ∈ U then some (Fintype.equivFinOfCardEq (Fintype.card_coe U) ⟨v, hv⟩) else none

theorem numbering_spec (U : Finset V) : Numbering (numbering U) U := by
  classical
  constructor
  · intro v
    unfold numbering
    split <;> simp_all
  · intro v w i h₁ h₂
    unfold numbering at h₁ h₂
    split at h₁ <;> split at h₂ <;> try contradiction
    exact congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe U)).injective
      (Option.some.inj (h₁.trans h₂.symm)))

def get (d : X) (t : Vector X n) (v : V) : X :=
  (slot v).elim d (fun i => t[i.val])

def put (t : Vector X n) (v : V) (x : X) : Vector X n :=
  (slot v).elim t (fun i => t.set i.val x)

theorem get_replicate (d : X) : get slot d (Vector.replicate n d) = fun _ => d := by
  funext v
  unfold get
  cases slot v <;> simp

theorem get_put [DecidableEq V] (hs : Numbering slot U) (d : X) (t : Vector X n)
    {v : V} (hv : v ∈ U) (x : X) :
    get slot d (put slot t v x) = Function.update (get slot d t) v x := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((hs.mem v).mpr hv)
  funext w
  by_cases he : w = v
  · subst w
    simp [get, put, hi]
  rw [Function.update_of_ne he]
  unfold get put
  rw [hi]
  cases hj : slot w with
  | none => rfl
  | some j =>
    have hn : i.val ≠ j.val := fun h => he (hs.unique hj (Fin.ext h ▸ hi))
    exact Vector.getElem_set_ne i.isLt j.isLt hn

structure Tables (V : Type*) (n : ℕ) where
  seen : Vector Bool n
  todo : List (V × V)
  pairs : List (V × V)

variable (adj : V → List V)

def view (t : Tables V n) : State V := ⟨get slot false t.seen, t.todo, t.pairs⟩

def start (r : V) : Tables V n :=
  ⟨put slot (Vector.replicate n false) r true, push adj r [], []⟩

def advance (t : Tables V n) : Tables V n :=
  match t.todo with
  | [] => t
  | (x,y) :: rest =>
    if (slot y).isSome = true ∧ get slot false t.seen y = false then
      ⟨put slot t.seen y true, push adj y rest, (x,y) :: t.pairs⟩
    else ⟨t.seen, rest, t.pairs⟩

def walk : ℕ → Tables V n → Tables V n
  | 0, t => t
  | i+1, t => walk i (advance slot adj t)

def sizes (es : List (V × V)) : Vector ℤ n :=
  es.foldl (fun t e => put slot t e.1 (get slot 1 t e.1 + get slot 1 t e.2))
    (Vector.replicate n 1)

def scores (total : ℤ) (sz : Vector ℤ n) (es : List (V × V)) : Vector ℤ n :=
  es.reverse.foldl (fun t e =>
    put slot t e.2 (get slot 0 t e.1 + total - 2 * get slot 1 sz e.2))
    (Vector.replicate n 0)

def choose (r : V) (es : List (V × V)) : V :=
  let sz := sizes slot es
  let z := scores slot (es.length + 1) sz es
  best (get slot 0 z) r es

def runCenter (r : V) (fuel : ℕ) : V :=
  choose slot r (walk slot adj fuel (start slot adj r)).pairs

section
variable [DecidableEq V]

theorem start_eq (hs : Numbering slot U) {r : V} (hr : r ∈ U) :
    view slot (start slot adj r) = init adj r := by
  have hz : Function.update (fun _ => false) r true = fun v => decide (v = r) := by
    funext v
    by_cases h : v = r <;> simp [h]
  simp only [view, start, init, get_put slot hs _ _ hr, get_replicate, hz]

theorem advance_eq (hs : Numbering slot U) (t : Tables V n) :
    view slot (advance slot adj t) = step adj (fun v => (slot v).isSome) (view slot t) := by
  unfold advance step view
  dsimp only
  cases h : t.todo with
  | nil => simp only [h]
  | cons e l =>
    rcases e with ⟨x,y⟩
    dsimp only
    split
    next h =>
      have hy := (hs.mem y).mp h.1
      simp only [get_put slot hs _ _ hy]
    next => rfl

theorem walk_eq (hs : Numbering slot U) (fuel : ℕ) (t : Tables V n) :
    view slot (walk slot adj fuel t) =
      run adj (fun v => (slot v).isSome) fuel (view slot t) := by
  induction fuel generalizing t with
  | zero => rfl
  | succ i ih => rw [walk, run, ih, advance_eq _ _ hs]

private theorem fold_eq (hs : Numbering slot U) (d : X) (t : Vector X n)
    (es : List (V × V)) (key : V × V → V) (f : (V → X) → (V × V) → X)
    (hk : ∀ e ∈ es, key e ∈ U) :
    get slot d (es.foldl (fun z e => put slot z (key e) (f (get slot d z) e)) t) =
      es.foldl (fun z e => Function.update z (key e) (f z e)) (get slot d t) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (fun p hp => hk p (List.mem_cons_of_mem e hp)),
      get_put _ hs _ _ (hk _ (List.mem_cons_self ..))]

private theorem pair_mem {es : List (V × V)} {r : V} (h : Order G T r U es) :
    ∀ e ∈ es, e.1 ∈ U ∧ e.2 ∈ U := by
  induction h with
  | initial => simp
  | attach _ hx _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _⟩
    · exact ⟨Finset.mem_insert_of_mem (ih e hm).1, Finset.mem_insert_of_mem (ih e hm).2⟩

theorem choose_eq (hs : Numbering slot U) {es : List (V × V)} {r : V}
    (h : Order G T r U es) : choose slot r es = selectMedian r es := by
  have hsz : get slot 1 (sizes slot es) = collect es (fun _ => 1) := by
    have he := fold_eq slot hs (1 : ℤ) (Vector.replicate n 1) es Prod.fst
      (fun z e => z e.1 + z e.2) (fun e he => (pair_mem h _ he).1)
    rw [get_replicate] at he
    exact he
  have hz (k : ℤ) (sz : Vector ℤ n) :
      get slot 0 (scores slot k sz es) = reroot k (get slot 1 sz) es := by
    have he := fold_eq slot hs (0 : ℤ) (Vector.replicate n 0) es.reverse Prod.snd
      (fun z e => z e.1 + k - 2 * get slot 1 sz e.2)
      (fun e he => (pair_mem h _ (List.mem_reverse.mp he)).2)
    rw [get_replicate] at he
    exact he
  simp only [choose, selectMedian, hz, hsz]

theorem runCenter_eq (hs : Numbering slot U) (ha : Incidence G T adj)
    (hc : Connected G T U) {r : V} (hr : r ∈ U) :
    runCenter slot adj r (budget adj U) =
      center adj (fun v => (slot v).isSome) r (budget adj U) := by
  have he := congrArg State.pairs (walk_eq slot adj hs (budget adj U) (start slot adj r))
  rw [start_eq slot adj hs hr] at he
  unfold runCenter center
  rw [← choose_eq slot hs (order adj _ ha hs.mem hc hr)]
  exact congrArg (choose slot r) he

end

open Classical in
theorem hierarchy_center (P : TreeCuts G T) (hs : Numbering slot U) (hu : P.Region U)
    (hn : U.Nonempty) (x : V) :
    runCenter slot (Search.build G T.toList) (U.toList.headD x)
      (budget (Search.build G T.toList) U) = P.computedCenter U x := by
  classical
  have hr : U.toList.headD x ∈ U := by
    rw [← Finset.mem_toList (s := U)]
    cases h : U.toList with
    | nil =>
      obtain ⟨v, hv⟩ := hn
      exact (List.not_mem_nil (h ▸ Finset.mem_toList.mpr hv)).elim
    | cons => simp
  have hi : (fun v => (slot v).isSome) = (fun v => decide (v ∈ U)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [hs.mem]
  rw [runCenter_eq slot _ hs (build_correct G T) (P.region_connected hu) hr, hi]
  rfl


/-- Build the adjacency table once, on the vertices incident to the
tree. Use a separate, potentially smaller numbering for each region. -/
def addEntry (t : Vector (List V) n) (x y : V) : Vector (List V) n :=
  put slot t x (y :: get slot [] t x)

def adjacency (G : LGraph V E) (es : List E) : Vector (List V) n :=
  es.reverse.foldl (fun t e => addEntry slot (addEntry slot t (G.src e) (G.dst e))
    (G.dst e) (G.src e)) (Vector.replicate n [])

section
variable [DecidableEq V]

private theorem addEntry_eq (hs : Numbering slot U) (t : Vector (List V) n)
    {x : V} (hx : x ∈ U) (y : V) :
    get slot [] (addEntry slot t x y) = prepend (get slot [] t) x y :=
  get_put slot hs _ _ hx _

theorem adjacency_eq (hs : Numbering slot U) (es : List E)
    (he : ∀ e ∈ es, G.src e ∈ U ∧ G.dst e ∈ U) :
    get slot [] (adjacency slot G es) = build G es := by
  unfold adjacency build
  rw [List.foldl_reverse, List.foldl_reverse]
  induction es with
  | nil => exact get_replicate slot []
  | cons e es ih =>
    obtain ⟨hx, hy⟩ := he e (List.mem_cons_self ..)
    rw [List.foldr_cons, List.foldr_cons, addEntry_eq slot hs _ hy,
      addEntry_eq slot hs _ hx, ih (fun i hi => he i (List.mem_cons_of_mem _ hi))]

theorem support_size (G : LGraph V E) (T : Finset E) :
    (endpoints G T).card ≤ 2 * T.card := by
  rw [endpoints, two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

end

open Classical in
/-- With the same root and incidence order as the mathematical hierarchy,
the vector program returns its exact center even in case of tied medians. -/
theorem hierarchy_root [Fintype V] [DecidableEq E] (P : TreeCuts G T) (i : ℕ) (x : V)
    (hs : Numbering slot (P.hierarchy.block i x)) {m : ℕ}
    (global : V → Option (Fin m)) (hg : Numbering global (endpoints G T)) :
    let neighbors := get global [] (adjacency global G T.toList)
    let W := P.hierarchy.block i x
    runCenter slot neighbors (W.toList.headD x) (budget neighbors W) = P.hierarchy.root i x := by
  have he : ∀ e ∈ T.toList, G.src e ∈ endpoints G T ∧ G.dst e ∈ endpoints G T := by
    intro e he
    have ht := Finset.mem_toList.mp he
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
  rw [adjacency_eq global hg _ he]
  exact hierarchy_center slot P hs (P.hierarchy.block_good i x) (P.hierarchy.block_nonempty i x) x

end GraphicMI.LGraph.TreeCuts.Search.Indexed
