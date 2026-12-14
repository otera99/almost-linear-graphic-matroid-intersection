module

public import GraphicMI.Gates

/-! Positive support of a routing. The proof uses the unit outgoing
capacity at a gate entry and at an output to exclude two distinct
incoming arcs of positive flow. It does not need flow decomposition. -/

@[expose] public section

namespace GraphicMI.Gates

variable {E O D : Type*} {N : Gates E O D} {M : ℕ}
  {F : Finset E} {f : Arc E O D → ℕ}

/-- Gate entries reachable along a chain of positive connectors. -/
inductive Visits (N : Gates E O D) (f : Arc E O D → ℕ) (e : E) : D → Prop
  | enter (b : Bool) {g : D} : N.entry e b = some g →
      0 < f (.inr (.inl (e,b))) → Visits N f e g
  | next {g p : D} : Visits N f e g → N.up g = some p →
      0 < f (.inr (.inr (g,true))) → Visits N f e p

def Takes (N : Gates E O D) (f : Arc E O D → ℕ) (e : E) (o : O) : Prop :=
  ∃ g, N.Visits f e g ∧ 0 < f (.inr (.inr (g,false))) ∧ N.exit g = o

def port : O ⊕ D → Node E O D
  | .inl o => output o
  | .inr g => gate g false

theorem from_port (x : O ⊕ D) (a : Arc E O D) :
    fromNode a = port x ↔ a = .inl x := by
  rcases x with o | g <;> rcases a with (o' | g') | (⟨e,b⟩ | ⟨p,b⟩) <;>
    simp [port, fromNode, gate, output, input]

variable [Fintype E] [Fintype O] [Fintype D]
  [DecidableEq E] [DecidableEq O] [DecidableEq D]

private theorem conservation (hf : (N.network 1 M).Routes F f)
    (v : Node E O D) (hv : v ≠ sink) :
    (∑ a, if fromNode a = v then (f a : ℤ) else 0) =
    (∑ a, if N.toNode a = v then (f a : ℤ) else 0) +
      ((F.filter fun e => input e = v).card : ℤ) := by
  have h := hf.2 v
  simp only [network, MaxFlow.balance, Finset.sum_sub_distrib, Ne.symm hv,
    ↓reduceIte, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

/-- The total incoming flow at a port equals the flow on its unit arc. -/
theorem port_inflow (hf : (N.network 1 M).Routes F f) (x : O ⊕ D) :
    (∑ a, if N.toNode a = port x then (f a : ℤ) else 0) = f (.inl x) := by
  have h := conservation hf (port x) (by cases x <;> simp [port, sink, gate, output])
  have hn : ∀ e : E, (input e : Node E O D) ≠ port x := by
    intro e; cases x <;> simp [port, input, output, gate]
  simp only [from_port, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hn,
    Finset.filter_false, Finset.card_empty, Nat.cast_zero, add_zero] at h
  exact h.symm

theorem unique_incoming (hf : (N.network 1 M).Routes F f)
    {x : O ⊕ D} {a b : Arc E O D}
    (ha : N.toNode a = port x) (hfa : 0 < f a)
    (hb : N.toNode b = port x) (hfb : 0 < f b) : a = b := by
  by_contra hne
  let q (i : Arc E O D) : ℤ := if N.toNode i = port x then f i else 0
  have hle : ∑ i ∈ ({a,b} : Finset _), q i ≤ ∑ i, q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by unfold q; split <;> simp)
  unfold q at hle
  rw [port_inflow hf x, Finset.sum_pair hne] at hle
  simp only [ha, hb, ↓reduceIte] at hle
  have hcap : f (.inl x) ≤ 1 := hf.1 (.inl x)
  omega

theorem visits_unique (hf : (N.network 1 M).Routes F f)
    {e i : E} {g : D} (he : N.Visits f e g) (hi : N.Visits f i g) : e = i := by
  induction he with
  | @enter b g h hpos =>
    have ha : N.toNode (.inr (.inl (e,b))) = port (.inr g) := by simp [toNode, target, h, port]
    cases hi with
    | enter b' h' hpos' =>
      have k := unique_incoming hf ha hpos (by simp [toNode, target, h', port]) hpos'
      exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj k))).1
    | next _ h' hpos' =>
      have k := unique_incoming hf ha hpos (by simp [toNode, target, h', port]) hpos'
      cases k
  | @next g p _ h hpos ih =>
    have ha : N.toNode (.inr (.inr (g,true))) = port (.inr p) := by simp [toNode, target, h, port]
    cases hi with
    | enter _ h' hpos' =>
      have k := unique_incoming hf ha hpos (by simp [toNode, target, h', port]) hpos'
      cases k
    | next hvisit h' hpos' =>
      have k := unique_incoming hf ha hpos (by simp [toNode, target, h', port]) hpos'
      cases k
      exact ih hvisit

theorem takes_unique (hf : (N.network 1 M).Routes F f) {e i : E} {o : O}
    (he : N.Takes f e o) (hi : N.Takes f i o) : e = i := by
  obtain ⟨g, heg, hfg, rfl⟩ := he
  obtain ⟨p, hip, hfp, hp⟩ := hi
  have h := unique_incoming hf (x := .inl (N.exit g)) (a := .inr (.inr (g,false)))
    rfl hfg (b := .inr (.inr (p,false))) (by simp [toNode, target, hp, port]) hfp
  cases h
  exact visits_unique hf heg hip

private theorem outgoing (hf : (N.network 1 M).Routes F f)
    {v : Node E O D} (hv : v ≠ sink)
    (h : (∃ a, N.toNode a = v ∧ 0 < f a) ∨ ∃ e ∈ F, input e = v) :
    ∃ a, fromNode a = v ∧ 0 < f a := by
  by_contra! hn
  have hz : (∑ a, if fromNode a = v then (f a : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · simp [Nat.eq_zero_of_le_zero (hn i ‹_›)]
    · rfl
  rw [conservation hf v hv] at hz
  let q (a : Arc E O D) : ℤ := if N.toNode a = v then f a else 0
  have hq : ∀ a ∈ Finset.univ, 0 ≤ q a := by intros; unfold q; split <;> simp
  rcases h with ⟨a, ha, hfa⟩ | ⟨e, he, hve⟩
  · have hle := Finset.single_le_sum hq (Finset.mem_univ a)
    change q a ≤ ∑ j, q j at hle
    have hqa : q a = f a := by simp [q, ha]
    unfold q at hqa hle
    omega
  · have hl : 0 < (F.filter (fun i => input i = v)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he,hve⟩⟩
    have hle := Finset.sum_nonneg hq
    unfold q at hle
    omega

theorem start_positive (hf : (N.network 1 M).Routes F f) {e : E} (he : e ∈ F) :
    ∃ (b : Bool) (g : D), N.entry e b = some g ∧ 0 < f (.inr (.inl (e,b))) := by
  obtain ⟨a, ha, hpos⟩ := outgoing hf (v := input e) (by simp [input, sink]) (.inr ⟨e, he, rfl⟩)
  rcases a with (o | g) | (⟨i,b⟩ | ⟨g,b⟩) <;>
    simp [fromNode, input, output, gate] at ha
  subst i
  cases h : N.entry e b with
  | some g => exact ⟨b, g, h, hpos⟩
  | none =>
    have hc := hf.1 (.inr (.inl (e,b)))
    simp [network, capacity, target, h] at hc
    omega

theorem continue_positive (hf : (N.network 1 M).Routes F f)
    {e : E} {g : D} (hv : N.Visits f e g) :
    0 < f (.inr (.inr (g,false))) ∨
      ∃ p, N.up g = some p ∧ 0 < f (.inr (.inr (g,true))) := by
  have hgate : 0 < f (.inl (.inr g)) := by
    have hin : ∃ a, N.toNode a = gate g false ∧ 0 < f a := by
      cases hv with
      | enter b h hp => exact ⟨_, by simp [toNode, target, h], hp⟩
      | next _ h hp => exact ⟨_, by simp [toNode, target, h], hp⟩
    obtain ⟨a, h, hp⟩ := outgoing hf (v := gate g false) (by simp [gate, sink]) (.inl hin)
    rw [(from_port (.inr g) a).mp h] at hp
    exact hp
  obtain ⟨a, ha, hpos⟩ := outgoing hf (v := gate g true) (by simp [gate, sink])
    (.inl ⟨.inl (.inr g), rfl, hgate⟩)
  rcases a with (o | d) | (⟨i,b⟩ | ⟨d,b⟩) <;>
    simp [fromNode, input, output, gate] at ha
  subst d
  cases b with
  | false => exact .inl hpos
  | true =>
    cases h : N.up g with
    | some p => exact .inr ⟨p, rfl, hpos⟩
    | none =>
      have hc := hf.1 (.inr (.inr (g,true)))
      simp [network, capacity, target, h] at hc
      omega

end GraphicMI.Gates
