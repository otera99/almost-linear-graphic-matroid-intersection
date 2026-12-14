module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Powerset

/-!
# Integral routing and cuts for directed multigraphs

Arcs carry distinct labels, so parallel arcs do not require any preprocessing.
To augment from a source, collect vertex sets within which one can send a
further unit to every vertex, possibly with different flows for different
destinations. The union has the same property. Every arc crossing its boundary
is unchanged in every witness inside the union, so a residual boundary arc
would let us extend the union by one vertex.
-/

@[expose] public section

namespace GraphicMI.MaxFlow

variable {V A E : Type*} [Fintype A] [DecidableEq V]

/-- Net outflow at a vertex. A loop contributes zero. -/
def balance (tail head : A → V) (f : A → ℕ) (v : V) : ℤ :=
  ∑ a, ((if tail a = v then (f a : ℤ) else 0) - (if head a = v then (f a : ℤ) else 0))

/-- Capacity of all arcs leaving S. -/
def cut (tail head : A → V) (cap : A → ℕ) (S : Finset V) : ℕ :=
  ∑ a, if tail a ∈ S ∧ head a ∉ S then cap a else 0

theorem balance_sum (tail head : A → V) (f : A → ℕ) (S : Finset V) :
    ∑ v ∈ S, balance tail head f v =
      ∑ a, ((if tail a ∈ S then (f a : ℤ) else 0) - (if head a ∈ S then (f a : ℤ) else 0)) := by
  unfold balance
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

theorem balance_le_cut (tail head : A → V) (cap f : A → ℕ) (h : ∀ a, f a ≤ cap a)
    (S : Finset V) : ∑ v ∈ S, balance tail head f v ≤ (cut tail head cap S : ℤ) := by
  rw [balance_sum, cut, Nat.cast_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ht : tail a ∈ S <;> by_cases hh : head a ∈ S <;> simp [ht, hh, h a]

private theorem balance_update [DecidableEq A] (tail head : A → V) (g : A → ℕ)
    (a : A) (n : ℕ) (v : V) :
    balance tail head (Function.update g a n) v - balance tail head g v =
      (if tail a = v then (n : ℤ) - g a else 0) -
      (if head a = v then (n : ℤ) - g a else 0) := by
  unfold balance
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · rw [Function.update_self]
    split <;> split <;> omega
  · intro b _ hba
    rw [Function.update_of_ne hba, sub_self]
  · simp

variable [Fintype V]

/-- One-unit augmentation to any admissible target or a tight cut
containing none of these targets. The starting assignment need only
respect capacities. It can already have multiple supply and demand vertices. -/
theorem augment_to_or_cut (tail head : A → V) (cap f : A → ℕ) (s : V) (target : V → Prop)
    (hf : ∀ a, f a ≤ cap a) :
    (∃ t, target t ∧ ∃ g : A → ℕ, (∀ a, g a ≤ cap a) ∧ ∀ v,
      balance tail head g v = balance tail head f v +
        (if s = v then 1 else 0) - (if t = v then 1 else 0)) ∨
    ∃ S : Finset V, s ∈ S ∧ (∀ t ∈ S, ¬ target t) ∧
      ∑ v ∈ S, balance tail head f v = (cut tail head cap S : ℤ) := by
  classical
  let Sends (x : V) (g : A → ℕ) := (∀ a, g a ≤ cap a) ∧ ∀ v,
    balance tail head g v = balance tail head f v +
      (if s = v then 1 else 0) - (if x = v then 1 else 0)
  let Inside (S : Finset V) (g : A → ℕ) :=
    ∀ a, g a ≠ f a → tail a ∈ S ∧ head a ∈ S
  let Good (S : Finset V) := ∀ x ∈ S, ∃ g, Sends x g ∧ Inside S g
  let R := Finset.univ.filter fun x => ∃ S, Good S ∧ x ∈ S
  have sub {S : Finset V} (hS : Good S) {x : V} (hx : x ∈ S) : x ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, hx⟩
  have good : Good R := by
    intro x hx
    obtain ⟨S, hS, hxS⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨g, hg, hi⟩ := hS x hxS
    exact ⟨g, hg, fun a ha => ⟨sub hS (hi a ha).1, sub hS (hi a ha).2⟩⟩
  have extend {x : V} {g : A → ℕ} (hg : Sends x g) (hi : Inside (insert x R) g) : x ∈ R := by
    refine sub (S := insert x R) ?_ (Finset.mem_insert_self _ _)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨g, hg, hi⟩
    obtain ⟨g', hg', hi'⟩ := good y hy
    exact ⟨g', hg', fun a ha => ⟨Finset.mem_insert_of_mem (hi' a ha).1,
      Finset.mem_insert_of_mem (hi' a ha).2⟩⟩
  have hs : s ∈ R := extend (g := f) ⟨hf, fun _ => by omega⟩ (fun _ h => (h rfl).elim)
  by_cases ht : ∃ t ∈ R, target t
  · obtain ⟨t, ht, htarget⟩ := ht
    obtain ⟨g, hg, _⟩ := good t ht
    exact Or.inl ⟨t, htarget, g, hg⟩
  have out (a : A) (hx : tail a ∈ R) (hy : head a ∉ R) : f a = cap a := by
    obtain ⟨g, ⟨hcap, hbal⟩, hi⟩ := good _ hx
    have ha : g a = f a := by_contra fun ne => hy (hi a ne).2
    by_contra ne
    refine hy (extend (g := Function.update g a (g a + 1)) ⟨?_, ?_⟩ ?_)
    · intro b
      by_cases he : b = a
      · subst b
        rw [Function.update_self, ha]
        exact Nat.lt_of_le_of_ne (hf a) ne
      · rw [Function.update_of_ne he]
        exact hcap b
    · intro v
      have hd := balance_update tail head g a (g a + 1) v
      have := hbal v
      split_ifs at hd this ⊢ <;> omega
    · intro b hb
      by_cases he : b = a
      · subst b
        exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _⟩
      rw [Function.update_of_ne he] at hb
      exact ⟨Finset.mem_insert_of_mem (hi b hb).1, Finset.mem_insert_of_mem (hi b hb).2⟩
  have back (a : A) (hx : tail a ∉ R) (hy : head a ∈ R) : f a = 0 := by
    obtain ⟨g, ⟨hcap, hbal⟩, hi⟩ := good _ hy
    have ha : g a = f a := by_contra fun ne => hx (hi a ne).1
    by_contra ne
    refine hx (extend (g := Function.update g a (g a - 1)) ⟨?_, ?_⟩ ?_)
    · intro b
      by_cases he : b = a
      · subst b
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hcap a)
      · rw [Function.update_of_ne he]
        exact hcap b
    · intro v
      have hd := balance_update tail head g a (g a - 1) v
      have := hbal v
      split_ifs at hd this ⊢ <;> omega
    · intro b hb
      by_cases he : b = a
      · subst b
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hy⟩
      rw [Function.update_of_ne he] at hb
      exact ⟨Finset.mem_insert_of_mem (hi b hb).1, Finset.mem_insert_of_mem (hi b hb).2⟩
  refine Or.inr ⟨R, hs, fun t ht' hp => ht ⟨t, ht', hp⟩, ?_⟩
  rw [balance_sum, cut, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hx : tail a ∈ R <;> by_cases hy : head a ∈ R
  · simp [hx, hy]
  · simp [hx, hy, out a hx hy]
  · simp [hx, hy, back a hx hy]
  · simp [hx, hy]

/-- One-unit augmentation to a fixed target, or a tight separating cut. -/
theorem augment_or_cut (tail head : A → V) (cap f : A → ℕ) (s t : V)
    (hf : ∀ a, f a ≤ cap a) :
    (∃ g : A → ℕ, (∀ a, g a ≤ cap a) ∧ ∀ v,
      balance tail head g v = balance tail head f v +
        (if s = v then 1 else 0) - (if t = v then 1 else 0)) ∨
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ ∑ v ∈ S, balance tail head f v = (cut tail head cap S : ℤ) := by
  rcases augment_to_or_cut tail head cap f s (· = t) hf with
    ⟨_, rfl, h⟩ | ⟨S, hs, ht, h⟩
  · exact .inl h
  · exact .inr ⟨S, hs, fun hm => ht _ hm rfl, h⟩

omit [Fintype A] [Fintype V] in
theorem sum_supply (input : E → V) (I : Finset E) (S : Finset V) :
    ∑ v ∈ S, ((I.filter fun e => input e = v).card : ℤ) =
      ((I.filter fun e => input e ∈ S).card : ℤ) := by
  simp only [← Finset.sum_boole]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_ite_eq S (input e) (fun _ => (1 : ℤ))

/-- A multi-source form of integral max-flow min-cut. Each selected label
sends one unit from its input vertex to the common terminal. The input map
may have repeated values and the labels need not form a finite type. -/
theorem route_of_cuts (tail head : A → V) (cap : A → ℕ) (input : E → V) (I : Finset E)
    (t : V) (h : ∀ S : Finset V, t ∉ S → (I.filter fun e => input e ∈ S).card ≤ cut tail head cap S) :
    ∃ f : A → ℕ, (∀ a, f a ≤ cap a) ∧ ∀ v,
      balance tail head f v =
        ((I.filter fun e => input e = v).card : ℤ) - (if t = v then (I.card : ℤ) else 0) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => by simp [balance]⟩
  | insert e I he ih =>
    have prev (S : Finset V) (ht : t ∉ S) :
        (I.filter fun i => input i ∈ S).card ≤ cut tail head cap S :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e I))).trans
        (h S ht)
    obtain ⟨f, hf, hbal⟩ := ih prev
    rcases augment_or_cut tail head cap f (input e) t hf with
      ⟨g, hg, hstep⟩ | ⟨S, hin, hout, heq⟩
    · refine ⟨g, hg, fun v => ?_⟩
      rw [hstep v, hbal v, Finset.card_insert_of_notMem he, Finset.filter_insert]
      have hnot : e ∉ I.filter (fun i => input i = v) :=
        fun hmem => he (Finset.mem_filter.mp hmem).1
      by_cases hv : input e = v <;> by_cases ht : t = v <;>
        simp only [hv, ht, ↓reduceIte, Finset.card_insert_of_notMem hnot] <;> omega
    · have hnot : e ∉ I.filter (fun i => input i ∈ S) :=
        fun hmem => he (Finset.mem_filter.mp hmem).1
      have hcut := h S hout
      simp only [Finset.filter_insert, hin, ↓reduceIte, Finset.card_insert_of_notMem hnot] at hcut
      simp only [hbal, Finset.sum_sub_distrib, sum_supply, Finset.sum_ite_eq, hout,
        ↓reduceIte, sub_zero] at heq
      omega

/-- The cut lower bounds characterize single-sink integral routability. -/
theorem route_iff_cuts (tail head : A → V) (cap : A → ℕ) (input : E → V) (I : Finset E)
    (t : V) :
    (∃ f : A → ℕ, (∀ a, f a ≤ cap a) ∧ ∀ v,
      balance tail head f v =
        ((I.filter fun e => input e = v).card : ℤ) - (if t = v then (I.card : ℤ) else 0)) ↔
    (∀ S : Finset V, t ∉ S → (I.filter fun e => input e ∈ S).card ≤ cut tail head cap S) := by
  refine ⟨?_, route_of_cuts tail head cap input I t⟩
  rintro ⟨f, hf, hbal⟩ S ht
  have h := balance_le_cut tail head cap f hf S
  simp only [hbal, Finset.sum_sub_distrib, sum_supply, Finset.sum_ite_eq, ht,
    ↓reduceIte, sub_zero] at h
  omega

/-- An integral flow of any prescribed value below every s–t cut. -/
theorem flow_of_cuts (tail head : A → V) (cap : A → ℕ) (s t : V) (n : ℕ)
    (h : ∀ S : Finset V, s ∈ S → t ∉ S → n ≤ cut tail head cap S) :
    ∃ f : A → ℕ, (∀ a, f a ≤ cap a) ∧ ∀ v,
      balance tail head f v = (if s = v then (n : ℤ) else 0) - (if t = v then (n : ℤ) else 0) := by
  have hcut (S : Finset V) (ht : t ∉ S) :
      ((Finset.range n).filter fun _ => s ∈ S).card ≤ cut tail head cap S := by
    by_cases hs : s ∈ S
    · simpa [hs] using h S hs ht
    · simp [hs]
  obtain ⟨f, hf, hbal⟩ := route_of_cuts tail head cap (fun _ : ℕ => s) (Finset.range n) t hcut
  refine ⟨f, hf, fun v => ?_⟩
  by_cases hs : s = v <;> simpa [hs] using hbal v

/-- A flow and a separating cut of equal value. Together with
`balance_le_cut`, this witnesses optimality of both. -/
theorem max_flow_min_cut (tail head : A → V) (cap : A → ℕ) (s t : V) (hne : s ≠ t) :
    ∃ (S : Finset V) (f : A → ℕ), s ∈ S ∧ t ∉ S ∧ (∀ a, f a ≤ cap a) ∧ ∀ v,
      balance tail head f v = (if s = v then (cut tail head cap S : ℤ) else 0) -
        (if t = v then (cut tail head cap S : ℤ) else 0) := by
  let cuts := Finset.univ.filter (fun S : Finset V => s ∈ S ∧ t ∉ S)
  have hne' : cuts.Nonempty := ⟨{s}, by simp [cuts, Ne.symm hne]⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image cuts (cut tail head cap) hne'
  obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨f, hf, hbal⟩ := flow_of_cuts tail head cap s t (cut tail head cap S)
    (fun T hst htt => hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, htt⟩))
  exact ⟨S, f, hs, ht, hf, hbal⟩

end GraphicMI.MaxFlow
