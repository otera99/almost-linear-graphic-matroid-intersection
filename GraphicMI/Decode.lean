module

public import GraphicMI.Support
public import GraphicMI.CutBound
public import GraphicMI.RoundSide

/-!
# Paths followed by positive flow in a region

We use a separate type D for occurrences of tree edges at gates. A single
tree edge can occur at several levels, but its output is shared globally.
The only assumptions on Layout are about a static decomposition of T.
The results about supports quantify over every integral flow.
-/

@[expose] public section

namespace GraphicMI.Gates

variable {V E O D R : Type*} {N : Gates E O D} {G : LGraph V E}

inductive Above (N : Gates E O D) : D → D → Prop
  | here (x) : Above N x x
  | step {x p z} : N.up x = some p → Above N p z → Above N x z

/-- Gate g belongs to the portion from endpoint b to the center. -/
def Leg (N : Gates E O D) (e : E) (b : Bool) (g : D) : Prop :=
  ∃ x, N.entry e b = some x ∧ N.Above x g

namespace Realization

variable (H : N.Realization G)

def label (g : D) : E := H.edge (N.exit g)

theorem depth_le {x g : D} (h : N.Above x g) : H.depth g ≤ H.depth x := by
  induction h with
  | here => exact le_rfl
  | step hu _ ih => exact ih.trans (H.upward _ _ hu).2.le

variable [Fintype E] [Fintype O] [Fintype D]
  [DecidableEq E] [DecidableEq O] [DecidableEq D]
  {F : Finset E} {M : ℕ} {f : Arc E O D → ℕ}

/-- Follow a unit of flow. Every ancestor on the prefix leading through
the assigned gate is reached. No assumption about the positive support
of an optimal flow is needed. -/
theorem follow (hf : (N.network 1 M).Routes F f) {e : E} (x : D)
    (hv : N.Visits f e x) :
    ∃ g, N.Above x g ∧ N.Takes f e (N.exit g) ∧
      ∀ y, N.Above x y → H.depth g ≤ H.depth y → N.Visits f e y := by
  rcases continue_positive hf hv with h | ⟨p, hu, hpos⟩
  · refine ⟨x, .here _, ⟨x, hv, h, rfl⟩, ?_⟩
    intro y hy hdepth
    cases hy with
    | here => exact hv
    | step hu' hp =>
      exact (not_lt_of_ge hdepth ((H.depth_le hp).trans_lt (H.upward _ _ hu').2)).elim
  · have hlt := (H.upward x p hu).2
    obtain ⟨g, hg, hx, hreach⟩ := follow hf p (.next hv hu hpos)
    refine ⟨g, .step hu hg, hx, ?_⟩
    intro y hy hdepth
    cases hy with
    | here => exact hv
    | step hu' hp =>
      cases Option.some.inj (hu.symm.trans hu')
      exact hreach y hp hdepth
termination_by H.depth x

theorem pick_exit (hf : (N.network 1 M).Routes F f) {e : E} (he : e ∈ F) :
    ∃ b g, N.Leg e b g ∧ N.Takes f e (N.exit g) ∧
      ∀ y, N.Leg e b y → H.depth g ≤ H.depth y → N.Visits f e y := by
  obtain ⟨b, x, hx, hpos⟩ := start_positive hf he
  obtain ⟨g, hg, ht, hr⟩ := H.follow hf x (.enter b hx hpos)
  refine ⟨b, g, ⟨x,hx,hg⟩, ht, ?_⟩
  rintro y ⟨z, hz, hzy⟩
  cases Option.some.inj (hx.symm.trans hz)
  exact hr y hzy

end Realization

/-- Static geometric properties of a centroid decomposition. Branch identifiers
and child depths are local to a region. The last field expresses that each tree
edge occurs at most once per level, even across different regions. -/
structure Layout (R : Type*) [DecidableEq E] (H : N.Realization G) (T : Finset E) (K : ℕ) where
  region : E → R
  level : R → ℕ
  side : E → Bool → ℕ
  branch : R → E → ℕ
  depth : R → E → ℕ
  path : E → Finset E
  edge_inj : Function.Injective H.edge
  different : ∀ e, side e false ≠ side e true
  levels : ∀ e, 2 * (level (region e) + 1) ≤ K
  paths : ∀ e, G.PathIn T e (path e)
  cover : ∀ e i, i ∈ path e ↔ ∃ b g, N.Leg e b g ∧ H.label g = i
  local_data : ∀ e b g, N.Leg e b g →
    branch (region e) (H.label g) = side e b ∧ depth (region e) (H.label g) = H.depth g
  unique : ∀ e i b a g h, N.Leg e b g → N.Leg i a h →
    level (region e) = level (region i) → H.label g = H.label h →
    region e = region i ∧ g = h

namespace Layout

variable [DecidableEq E] {T : Finset E} {K : ℕ} {H : N.Realization G}
  (L : Layout R H T K)

theorem separated {e i : E} (hl : L.level (L.region e) = L.level (L.region i))
    (hne : L.region e ≠ L.region i) : Disjoint (L.path e) (L.path i) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, g, hg, h₁⟩ := (L.cover e x).mp hx
  obtain ⟨b, h, hh, h₂⟩ := (L.cover i x).mp hy
  exact hne (L.unique e i a b g h hg hh hl (h₁.trans h₂.symm)).1

variable [Fintype E] [Fintype O] [Fintype D] [DecidableEq O] [DecidableEq D]

/-- Build the exchange geometry for a specified row assignment. Both the
ordered branches and the level are fixed, so the tag can be evaluated
without constructing the proof-only paths and prefixes. -/
theorem geometry_of_assignment {M : ℕ} {F : Finset E} {f : Arc E O D → ℕ}
    (hf : (N.network 1 M).Routes F f) (start : E → Bool) (out : E → E)
    (h : ∀ e ∈ F, ∃ g, N.Leg e (start e) g ∧ H.label g = out e ∧ N.Takes f e (N.exit g) ∧
      ∀ y, N.Leg e (start e) y → H.depth g ≤ H.depth y → N.Visits f e y) :
    ∃ A : ExchangeGeometry R F out L.path, Set.InjOn out (F : Set E) ∧
      A.region = L.region ∧ A.level = L.level ∧ A.start = (fun e => L.side e (start e)) ∧
      A.finish = (fun e => L.side e (!(start e))) ∧
      ∀ e ∈ F, ∃ o, H.edge o = out e ∧ N.Takes f e o := by
  classical
  let pref (e : E) := (Finset.univ.filter fun g =>
    N.Leg e (start e) g ∧ N.Visits f e g).image H.label
  have mem (e x : E) : x ∈ pref e ↔
      ∃ g, N.Leg e (start e) g ∧ N.Visits f e g ∧ H.label g = x := by
    simp [pref, and_assoc]
  have inj : Set.InjOn out (F : Set E) := by
    intro e he i hi heq
    obtain ⟨g, _, hg, hte, _⟩ := h e he
    obtain ⟨p, _, hp, hti, _⟩ := h i hi
    have heq' : N.exit g = N.exit p := L.edge_inj (hg.trans (heq.trans hp.symm))
    exact takes_unique hf (heq' ▸ hte) hti
  have diff (e : E) : L.side e (start e) ≠ L.side e (!(start e)) := by
    cases start e
    · exact L.different e
    · exact Ne.symm (L.different e)
  refine ⟨⟨L.region, L.level, (fun e => L.side e (start e)),
    (fun e => L.side e (!(start e))), pref, L.branch, L.depth, (fun e _ => diff e),
    ?_, ?_, ?_, (fun _ _ _ _ => L.separated), ?_, ?_⟩,
    inj, rfl, rfl, rfl, rfl, ?_⟩
  · intro e he
    obtain ⟨g, hg, ho, _, hr⟩ := h e he
    exact (mem _ _).mpr ⟨g, hg, hr g hg le_rfl, ho⟩
  · intro e _ x hx
    obtain ⟨g, hg, _, ho⟩ := (mem e x).mp hx
    exact (L.cover _ _).mpr ⟨_, g, hg, ho⟩
  · intro e he
    obtain ⟨g, hg, ho, _⟩ := h e he
    rw [← ho]
    exact (L.local_data _ _ _ hg).1
  · intro e _ i _ hreg hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨g, hg, hvg, ho⟩ := (mem e x).mp hx
    obtain ⟨p, hp, hvp, hp'⟩ := (mem i x).mp hy
    have heq := (L.unique _ _ _ _ _ _ hg hp (congrArg L.level hreg) (ho.trans hp'.symm)).2
    subst p
    exact hne (visits_unique hf hvp hvg)
  · intro e he x hx hn
    obtain ⟨g, hg, ho, _, hr⟩ := h e he
    obtain ⟨b, y, hy, rfl⟩ := (L.cover _ _).mp hx
    obtain ⟨hb, hd⟩ := L.local_data _ _ _ hy
    by_cases hbe : b = start e
    · subst b
      left
      refine ⟨hb, ?_⟩
      rw [← ho, hd, (L.local_data _ _ _ hg).2]
      exact lt_of_not_ge (fun hle => hn ((mem _ _).mpr ⟨y, hy, hr y hy hle, rfl⟩))
    · right
      have heq : b = !(start e) := by cases b <;> cases hs : start e <;> simp_all
      exact hb.trans (congrArg (L.side e) heq)
  · intro e he
    obtain ⟨g, _, heq, ht, _⟩ := h e he
    exact ⟨N.exit g, heq, ht⟩

include L in
/-- Observation 13 and the geometric inputs of Lemma 19, with output
witnesses for the scaled update. -/
theorem decode_takes {M : ℕ} {F : Finset E} {f : Arc E O D → ℕ}
    (hf : (N.network 1 M).Routes F f) :
    ∃ (out : E → E) (path : E → Finset E) (A : ExchangeGeometry R F out path),
      (∀ e ∈ F, G.PathIn T e (path e)) ∧ Set.InjOn out (F : Set E) ∧
      (∀ e ∈ F, 2 * (A.level (A.region e) + 1) ≤ K) ∧
      ∀ e ∈ F, ∃ o, H.edge o = out e ∧ N.Takes f e o := by
  classical
  have hex (e : E) : ∃ (b : Bool) (x : E), e ∈ F →
      ∃ g, N.Leg e b g ∧ H.label g = x ∧ N.Takes f e (N.exit g) ∧
        ∀ y, N.Leg e b y → H.depth g ≤ H.depth y → N.Visits f e y := by
    by_cases he : e ∈ F
    · obtain ⟨b, g, hg, ht, hr⟩ := H.pick_exit hf he
      exact ⟨b, H.label g, fun _ => ⟨g, hg, rfl, ht, hr⟩⟩
    · exact ⟨false, e, fun h => (he h).elim⟩
  choose start out h using hex
  obtain ⟨A, hi, hr, hl, _, _, ht⟩ := L.geometry_of_assignment hf start out h
  exact ⟨out, L.path, A, fun e _ => L.paths e, hi,
    fun e _ => by rw [hl, hr]; exact L.levels e, ht⟩

include L in
/-- Observation 13 and the geometric inputs of Lemma 19. -/
theorem decode {M : ℕ} {F : Finset E} {f : Arc E O D → ℕ}
    (hf : (N.network 1 M).Routes F f) :
    ∃ (out : E → E) (path : E → Finset E) (A : ExchangeGeometry R F out path),
      (∀ e ∈ F, G.PathIn T e (path e)) ∧ Set.InjOn out (F : Set E) ∧
      ∀ e ∈ F, 2 * (A.level (A.region e) + 1) ≤ K := by
  obtain ⟨out, path, A, hp, hi, hl, _⟩ := L.decode_takes hf
  exact ⟨out, path, A, hp, hi, hl⟩

/-- A verified instance of the one-sided requirements of a round. -/
def roundSide {M : ℕ} (hM : Fintype.card E ≤ M) (L : Layout R H T K) :
    RoundSide G T K where
  Node := Gates.Node E O D
  Arc := Gates.Arc E O D
  Region := R
  net := N.network 1 M
  routes I hI := H.route_forest ((Finset.card_le_univ I).trans hM) hI
  decode _ _ hf := L.decode hf

end Layout
end GraphicMI.Gates
