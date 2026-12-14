module

public import GraphicMI.CentroidAdj
public import GraphicMI.Hierarchy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A median in a finite subtree is a centroid. Moving along a branch
improves the sum of distances by at least twice its size minus the
region size. This also proves the required halving for a disconnected
forest by working separately within each component. -/

@[expose] public section
namespace GraphicMI.LGraph.TreeCuts

variable {V E : Type*} {G : LGraph V E} {T : Finset E} (P : TreeCuts G T)

structure Region (U : Finset V) : Prop where
  joined : ∀ {x y}, x ∈ U → y ∈ U → G.Joined T x y
  closed : ∀ {x y i z}, x ∈ U → y ∈ U → i ∈ P.path x y → G.Incident z i → z ∈ U

variable {U : Finset V} {x y c z : V}

theorem branch_closed (hx : G.Joined T c x) (hy : G.Joined T c y)
    (he : P.branch c x = P.branch c y) {i : E} (hi : i ∈ P.path x y)
    (hz : G.Incident z i) : P.branch c z = P.branch c x := by
  have hxy := hx.symm.trans hy
  have hcz := hx.trans (P.joined_of_mem_path hxy hi hz)
  have hne : c ≠ x := by
    rintro rfl
    have h := (P.branch_none hy).mp (he.symm.trans ((P.branch_none hx).mpr rfl))
    subst y
    simp at hi
  obtain ⟨j, hj, hc⟩ := P.first_edge hx hne
  have hb := (P.branch_iff hx).mpr ⟨hj,hc⟩
  have hj' := ((P.branch_iff hy).mp (he.symm.trans hb)).1
  obtain ⟨hjt, hcx⟩ := P.mem_path.mp hj
  have hcy := (P.mem_path.mp hj').2
  have heq : P.color j x = P.color j y := by
    cases h : P.color j c <;> cases h' : P.color j x <;>
      cases h'' : P.color j y <;> simp_all
  have hxz := P.constant_on_path hxy hi hz (P.color j) (by
    intro k hk
    apply P.constant _ hjt _ (P.mem_path.mp hk).1
    rintro rfl
    exact (P.mem_path.mp hk).2 heq)
  rw [hb, P.branch_iff hcz, mem_path, ← hxz]
  exact ⟨⟨hjt,hcx⟩,hc⟩

variable [DecidableEq E]

theorem region_filter (hu : P.Region U) (hc : c ∈ U) (x : V) :
    P.Region (U.filter fun y => P.branch c y = P.branch c x) := by
  constructor
  · intro a b ha hb
    exact hu.joined (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  · intro a b i z ha hb hi hz
    obtain ⟨ha',he⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',he'⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hu.closed ha' hb' hi hz,
      (P.branch_closed (hu.joined hc ha') (hu.joined hc hb') (he.trans he'.symm) hi hz).trans he⟩

def weight (U : Finset V) (x : V) := ∑ y ∈ U, P.dist x y

open Classical in
noncomputable def median (U : Finset V) (x : V) : V :=
  if h : U.Nonempty then (U.exists_min_image (P.weight U) h).choose else x

omit [DecidableEq E] in
theorem median_spec (h : U.Nonempty) (x : V) :
    P.median U x ∈ U ∧ ∀ y ∈ U, P.weight U (P.median U x) ≤ P.weight U y := by
  rw [median, dite_eq_left h]
  exact (U.exists_min_image (P.weight U) h).choose_spec

theorem half_of_weight_min (hu : P.Region U) (hx : x ∈ U) (hsize : 1 < U.card)
    (hc : c ∈ U) (hmin : ∀ v ∈ U, P.weight U c ≤ P.weight U v) :
    2 * (U.filter fun y => P.branch c y = P.branch c x).card ≤ U.card := by
  classical
  let S := U.filter fun y => P.branch c y = P.branch c x
  change 2 * S.card ≤ U.card
  by_cases he : c = x
  · have hs : S ⊆ {x} := by
      intro y hy
      obtain ⟨hy',hy''⟩ := Finset.mem_filter.mp hy
      have h := (P.branch_none (hu.joined hc hy')).mp
        (hy''.trans ((P.branch_none (hu.joined hc hx)).mpr he))
      exact Finset.mem_singleton.mpr (h.symm.trans he)
    have h := Finset.card_le_card hs
    rw [Finset.card_singleton] at h
    omega
  let s := P.hop (hu.joined hc hx) he
  have hp := hu.closed hc hx s.on_path s.parent_incident
  have hle := hmin s.parent hp
  change P.weight U c ≤ P.weight U s.parent at hle
  have hb := (P.branch_iff (hu.joined hc hx)).mpr ⟨s.on_path,s.child_incident⟩
  have estimate : P.weight U s.parent + S.card * 2 ≤ P.weight U c + U.card := by
    have hsum := Finset.sum_le_sum (s := U) (f := fun y => P.dist s.parent y +
      (if P.branch c y = P.branch c x then 2 else 0))
      (g := fun y => P.dist c y + 1) (by
        intro y hy
        split
        next h =>
          have hd := s.dist_shorter ((P.branch_iff (hu.joined hc hy)).mp (h.trans hb)).1
          omega
        next => simpa using s.dist_le y)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id,
      Nat.cast_id, mul_one] at hsum
    exact hsum
  omega

theorem median_half (hu : P.Region U) (hx : x ∈ U) (hsize : 1 < U.card) :
    2 * (U.filter fun y => P.branch (P.median U x) y =
      P.branch (P.median U x) x).card ≤ U.card := by
  obtain ⟨hc, hmin⟩ := P.median_spec ⟨x, hx⟩ x
  exact P.half_of_weight_min hu hx hsize hc hmin

omit [DecidableEq E] in
theorem region_connected (hu : P.Region U) : Search.Connected G T U := by
  classical
  rintro S hs ⟨x, hx⟩ hclosed
  refine Finset.Subset.antisymm hs (fun y hy => ?_)
  let b (v : V) := decide (v ∈ S)
  have hxy := hu.joined (hs hx) hy
  have heq : b x = b y := by
    apply G.joined_iff.mp (P.joined_path hxy)
    intro e he
    have hsrc := hu.closed (hs hx) hy he (z := G.src e) (Or.inl rfl)
    have hdst := hu.closed (hs hx) hy he (z := G.dst e) (Or.inr rfl)
    have link : G.Adjacent T (G.src e) (G.dst e) :=
      ⟨e, (P.mem_path.mp he).1, .inl ⟨rfl, rfl⟩⟩
    have eq : G.src e ∈ S ↔ G.dst e ∈ S :=
      ⟨fun h => hclosed _ h _ hdst link, fun h => hclosed _ h _ hsrc link.symm⟩
    simp [Cross, b, eq]
  simpa [b, hx] using heq

open Classical in
/-- Reuse the two incidence records of each tree label. For a nonempty
region the fallback vertex has no effect on the traversal root. -/
noncomputable def computedCenter (_P : TreeCuts G T) (U : Finset V) (x : V) : V :=
  let adj := Search.build G T.toList
  Search.center adj (fun v => decide (v ∈ U)) (U.toList.headD x) (Search.budget adj U)

omit [DecidableEq E] in
theorem computedCenter_eq (hn : U.Nonempty) (x y : V) :
    P.computedCenter U x = P.computedCenter U y := by
  unfold computedCenter
  cases h : U.toList with
  | nil =>
    obtain ⟨v, hv⟩ := hn
    exact (List.not_mem_nil (h ▸ Finset.mem_toList.mpr hv)).elim
  | cons => rfl

omit [DecidableEq E] in
theorem computedCenter_spec (hu : P.Region U) (hn : U.Nonempty) (x : V) :
    P.computedCenter U x ∈ U ∧ ∀ v ∈ U,
      P.weight U (P.computedCenter U x) ≤ P.weight U v := by
  classical
  have hr : U.toList.headD x ∈ U := by
    rw [← Finset.mem_toList (s := U)]
    cases h : U.toList with
    | nil =>
      obtain ⟨v, hv⟩ := hn
      exact (List.not_mem_nil (h ▸ Finset.mem_toList.mpr hv)).elim
    | cons => simp
  exact Search.center_spec _ (fun v => decide (v ∈ U)) P
    (Search.build_correct G T) (by simp) (P.region_connected hu) hr

variable [Fintype V]

open Classical in
noncomputable def component (_P : TreeCuts G T) (x : V) : Finset V :=
  Finset.univ.filter fun y => G.Joined T x y

omit [DecidableEq E] in
theorem mem_component : y ∈ P.component x ↔ G.Joined T x y := by
  classical
  simp [component]

omit [DecidableEq E] in
theorem component_region (x : V) : P.Region (P.component x) := by
  have conn : ∀ {a b}, a ∈ P.component x → b ∈ P.component x → G.Joined T a b :=
    fun ha hb => (P.mem_component.mp ha).symm.trans (P.mem_component.mp hb)
  refine ⟨conn, ?_⟩
  intro a b i z ha hb hi hz
  exact P.mem_component.mpr ((P.mem_component.mp ha).trans
    (P.joined_of_mem_path (conn ha hb) hi hz))

noncomputable def hierarchy : Hierarchy V (Option E) where
  start := P.component
  point x := P.mem_component.mpr (.refl x)
  same x y hy := by
    ext z
    have hxy := P.mem_component.mp hy
    rw [mem_component, mem_component]
    exact ⟨fun h => hxy.trans h, fun h => hxy.symm.trans h⟩
  Good := P.Region
  good := P.component_region
  center := P.computedCenter
  branch := P.branch
  center_mem _ hu hn x := (P.computedCenter_spec hu hn x).1
  center_eq _ _ hn := P.computedCenter_eq hn
  child_good _ hu x hx := P.region_filter hu (P.computedCenter_spec hu ⟨x,hx⟩ x).1 x
  child_half _ hu x hx hsize := by
    obtain ⟨hc, hmin⟩ := P.computedCenter_spec hu ⟨x,hx⟩ x
    exact P.half_of_weight_min hu hx hsize hc hmin

omit [DecidableEq E] in
/-- Isolated vertices never force a larger level budget. -/
theorem component_bound (hj : G.Joined T x y) (hne : x ≠ y) :
    (P.component x).card ≤ 2 * T.card := by
  classical
  have hs : P.component x ⊆ (T.image G.src ∪ T.image G.dst) := by
    intro z hz
    have hxz := P.mem_component.mp hz
    obtain ⟨w, hw, hzw⟩ : ∃ w, G.Joined T z w ∧ z ≠ w := by
      by_cases h : z = x
      · exact ⟨y, hxz.symm.trans hj, h ▸ hne⟩
      · exact ⟨x, hxz.symm, h⟩
    obtain ⟨i,hi,hz'⟩ := P.first_edge hw hzw
    have hit := (P.mem_path.mp hi).1
    apply Finset.mem_union.mpr
    exact hz'.imp (fun h => Finset.mem_image.mpr ⟨i,hit,h⟩)
      (fun h => Finset.mem_image.mpr ⟨i,hit,h⟩)
  rw [two_mul]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

end GraphicMI.LGraph.TreeCuts
