module

public import GraphicMI.Decode

/-!
# Decoding a unit routing by bounded walks

A row reads its two entry connectors and follows the positive upward
connector until it finds a positive exit. The second result of `chase`
is unused fuel, so the number of gate probes is observable. A gate
visited by one active input cannot be probed by another, even if the
input labels have the same endpoints.
-/

@[expose] public section

namespace GraphicMI.Gates

variable {V E O D : Type*} {N : Gates E O D} {G : LGraph V E}

/-- Prefer the first connector when possible. -/
def firstSide (f : Arc E O D → ℕ) (e : E) : Bool :=
  decide (f (.inr (.inl (e, false))) = 0)

/-- Tail-recursive walk. The fallback cases for exhausted fuel or missing
parents are unreachable for positive walks in a valid unit routing. -/
def chase (N : Gates E O D) (f : Arc E O D → ℕ) : ℕ → D → D × ℕ
  | 0, g => (g, 0)
  | n + 1, g =>
    if 0 < f (.inr (.inr (g, false))) then (g, n)
    else match N.up g with
      | none => (g, n)
      | some p => chase N f n p

namespace Realization

variable (H : N.Realization G)

/-- Output edge and gate-probe count for one row. The budget may be read
directly from the number of gate records, without computing any depths. -/
def row (bound : ℕ) (f : Arc E O D → ℕ) (e : E) : E × ℕ :=
  match N.entry e (firstSide f e) with
  | none => (e, 0)
  | some x =>
    let r := N.chase f bound x
    (H.label r.1, bound - r.2)

variable [Fintype E] [Fintype O] [Fintype D]
  [DecidableEq E] [DecidableEq O] [DecidableEq D]
  {F : Finset E} {M : ℕ} {f : Arc E O D → ℕ}

private theorem first_positive (hf : (N.network 1 M).Routes F f) {e : E} (he : e ∈ F) :
    ∃ g, N.entry e (firstSide f e) = some g ∧ N.Visits f e g := by
  by_cases h : f (.inr (.inl (e, false))) = 0
  · simp only [firstSide, h, decide_true]
    obtain ⟨b, g, hg, hp⟩ := start_positive hf he
    cases b with
    | false => omega
    | true => exact ⟨g, hg, .enter true hg hp⟩
  · simp only [firstSide, decide_eq_false h]
    cases hx : N.entry e false with
    | some x => exact ⟨x, rfl, .enter false hx (Nat.pos_of_ne_zero h)⟩
    | none =>
      have hc := hf.1 (.inr (.inl (e,false)))
      simp [network, capacity, target, hx] at hc
      exact (h hc).elim

/-- This set is only used as a proof measure, never computed. -/
private noncomputable def visited (N : Gates E O D) (f : Arc E O D → ℕ) (e : E) : Finset D := by
  classical
  exact Finset.univ.filter (N.Visits f e)

private noncomputable def remaining (f : Arc E O D → ℕ) (e : E) (x : D) : Finset D :=
  (visited N f e).filter fun y => H.depth y ≤ H.depth x

omit [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O] [DecidableEq D] in
private theorem mem_remaining {e : E} {x : D} (hv : N.Visits f e x) :
    x ∈ H.remaining f e x := by
  classical
  simp [remaining, visited, hv]

omit [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O] [DecidableEq D] in
private theorem decrease {e : E} {x p : D} (hv : N.Visits f e x) (hu : N.up x = some p) :
    (H.remaining f e p).card < (H.remaining f e x).card := by
  have hlt := (H.upward x p hu).2
  apply Finset.card_lt_card
  refine ⟨?_, fun h => (not_le_of_gt hlt) (Finset.mem_filter.mp (h (H.mem_remaining hv))).2⟩
  intro y hy
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hm, hd.trans hlt.le⟩

private theorem chase_spec (hf : (N.network 1 M).Routes F f) {e : E} (n : ℕ) (x : D)
    (hv : N.Visits f e x) (hn : (H.remaining f e x).card ≤ n) :
    let z := N.chase f n x
    n - z.2 ≤ (H.remaining f e x).card ∧
    N.Above x z.1 ∧ N.Takes f e (N.exit z.1) ∧
    ∀ y, N.Above x y → H.depth z.1 ≤ H.depth y → N.Visits f e y := by
  induction n generalizing x with
  | zero =>
    have := Finset.card_pos.mpr ⟨x, H.mem_remaining hv⟩
    omega
  | succ n ih =>
    rw [chase]
    split
    · have hc := Finset.card_pos.mpr ⟨x, H.mem_remaining hv⟩
      refine ⟨by dsimp only; omega, .here _, ⟨x, hv, ‹_›, rfl⟩, ?_⟩
      intro y hy hd
      cases hy with
      | here => exact hv
      | step hu hp =>
        exact (not_lt_of_ge hd ((H.depth_le hp).trans_lt (H.upward _ _ hu).2)).elim
    · obtain ⟨p, hu, hp⟩ := (continue_positive hf hv).resolve_left ‹_›
      rw [hu]
      have hlt := H.decrease hv hu
      obtain ⟨hc, hg, ht, hr⟩ := ih p (.next hv hu hp) (by omega)
      refine ⟨by dsimp only at hc ⊢; omega, .step hu hg, ht, ?_⟩
      intro y hy hd
      cases hy with
      | here => exact hv
      | step hu' hp' =>
        cases Option.some.inj (hu.symm.trans hu')
        exact hr y hp' hd

/-- The actual row decoder provides the output, the start-side data and
the prefix guarantee used by the exchange geometry. -/
theorem row_spec (hf : (N.network 1 M).Routes F f) {e : E} (he : e ∈ F)
    {bound : ℕ} (hb : Fintype.card D ≤ bound) :
    ∃ g, N.Leg e (firstSide f e) g ∧ H.label g = (H.row bound f e).1 ∧
      N.Takes f e (N.exit g) ∧ ∀ y, N.Leg e (firstSide f e) y →
        H.depth g ≤ H.depth y → N.Visits f e y := by
  obtain ⟨x, hx, hv⟩ := first_positive hf he
  obtain ⟨_, hg, ht, hr⟩ := H.chase_spec hf bound x hv ((Finset.card_le_univ _).trans hb)
  refine ⟨_, ⟨x, hx, hg⟩, by simp only [row, hx], ht, ?_⟩
  rintro y ⟨z, hz, hzy⟩
  cases Option.some.inj (hx.symm.trans hz)
  exact hr y hzy

/-- The sum of gate-probe counts on active inputs is at most the number
of gates, in addition to constant work per input. -/
theorem row_probes (hf : (N.network 1 M).Routes F f)
    {bound : ℕ} (hb : Fintype.card D ≤ bound) :
    ∑ e ∈ F, (H.row bound f e).2 ≤ Fintype.card D := by
  classical
  have hdis : Set.PairwiseDisjoint (F : Set E) (visited N f) := by
    intro e _ i _ hne
    apply Finset.disjoint_left.mpr
    intro x he hi
    exact hne (visits_unique hf (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hi).2)
  calc
    _ ≤ ∑ e ∈ F, (visited N f e).card := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨x, hx, hv⟩ := first_positive hf he
      have hc := (H.chase_spec hf bound x hv ((Finset.card_le_univ _).trans hb)).1
      simp only [row, hx]
      exact hc.trans (Finset.card_filter_le _ _)
    _ = (F.biUnion (visited N f)).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := Finset.card_le_univ _

end Realization
end GraphicMI.Gates
