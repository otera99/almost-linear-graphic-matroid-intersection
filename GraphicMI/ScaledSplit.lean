module

public import GraphicMI.ScaledRouting
public import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# The split network of §7.2

Each choice is a label in `E ⊕ E`. The reversed side is a unit supply
arc per original label, shared by its two choices. The two forward
branches have their own sinks, with one extra arc from the first sink
to the second. This lets us apply the coupling theorem directly.
-/

@[expose] public section

namespace GraphicMI

variable {V W E A B : Type*}

/-- Conservation at the terminal follows from summing over all vertices. -/
theorem RoutingNetwork.routes_of_ne_sink [Fintype V] [DecidableEq V] [Fintype A]
    (L : RoutingNetwork E V A) (F : Finset E) (g : A → ℕ)
    (hcap : ∀ a, g a ≤ L.cap a)
    (hbal : ∀ v, L.sink ≠ v → MaxFlow.balance L.tail L.head g v =
      ((F.filter fun e => L.input e = v).card : ℤ)) : L.Routes F g := by
  refine ⟨hcap, fun v => ?_⟩
  by_cases hv : L.sink = v
  · subst v
    have hsum : ∑ v, MaxFlow.balance L.tail L.head g v = 0 := by
      rw [MaxFlow.balance_sum]
      simp
    have ht := MaxFlow.sum_supply L.input F Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true] at ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L.sink)] at hsum ht
    have heq :
        ∑ v ∈ (Finset.univ.erase L.sink), MaxFlow.balance L.tail L.head g v =
        ∑ v ∈ (Finset.univ.erase L.sink), ((F.filter fun e => L.input e = v).card : ℤ) :=
      Finset.sum_congr rfl fun v hv => hbal v (Finset.mem_erase.mp hv).1.symm
    rw [heq] at hsum
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right hv, sub_zero, hbal v hv]

namespace ScaledSplit

/-- Each original edge may be sent to at most one of its two choices. -/
def choice (E : Type*) : RoutingNetwork (E ⊕ E) (E ⊕ Unit) E where
  tail := Sum.inl
  head := fun _ => .inr ()
  cap := fun _ => 1
  input := Sum.elim Sum.inl Sum.inl
  sink := .inr ()

/-- Connect the branch sinks by one arc whose capacity covers all choices. -/
def branches (L : RoutingNetwork E V A) (R : RoutingNetwork E W B) (M : ℕ) :
    RoutingNetwork (E ⊕ E) (V ⊕ W) (A ⊕ B ⊕ Unit) where
  tail := Sum.elim (Sum.inl ∘ L.tail) (Sum.elim (Sum.inr ∘ R.tail) (fun _ => .inl L.sink))
  head := Sum.elim (Sum.inl ∘ L.head) (Sum.elim (Sum.inr ∘ R.head) (fun _ => .inr R.sink))
  cap := Sum.elim L.cap (Sum.elim R.cap (fun _ => M))
  input := Sum.elim (Sum.inl ∘ L.input) (Sum.inr ∘ R.input)
  sink := .inr R.sink

abbrev Arc (E A B : Type*) := Coupling.Arc (E ⊕ E) E (A ⊕ B ⊕ Unit)

def network (L : RoutingNetwork E V A) (R : RoutingNetwork E W B) (M : ℕ)
    (w : E ⊕ E → ℤ) : CostNetwork ((E ⊕ Unit) ⊕ V ⊕ W) (Arc E A B) :=
  Coupling.network (choice E) (branches L R M) M w

variable {F : Finset (E ⊕ E)}

section Choice
variable [Fintype E] [DecidableEq E]

private theorem choice_balance (g : E → ℕ) (e : E) :
    MaxFlow.balance (choice E).tail (choice E).head g (.inl e) = (g e : ℤ) := by
  simp [choice, MaxFlow.balance]

omit [Fintype E] in
private theorem choice_supply (F : Finset (E ⊕ E)) (e : E) :
    ((F.filter fun x => (choice E).input x = .inl e).card : ℤ) =
      (if e ∈ F.toLeft then 1 else 0) + (if e ∈ F.toRight then 1 else 0) := by
  rw [← Finset.sum_boole, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [choice, Finset.sum_ite_eq']

theorem choice_iff : (choice E).Routable F ↔ Disjoint F.toLeft F.toRight := by
  constructor
  · rintro ⟨g, hcap, hbal⟩
    apply Finset.disjoint_left.mpr
    intro e he he'
    have h := hbal (.inl e)
    rw [choice_balance, choice_supply, ite_eq_left he, ite_eq_left he', ite_eq_right (by simp [choice])] at h
    have hle : g e ≤ 1 := hcap e
    omega
  · intro hd
    let g (e : E) := (if e ∈ F.toLeft then 1 else 0) + (if e ∈ F.toRight then 1 else 0)
    refine ⟨g, (choice E).routes_of_ne_sink F g ?_ ?_⟩
    · intro e
      change g e ≤ 1
      by_cases he : e ∈ F.toLeft
      · simp only [g, ite_eq_left he, ite_eq_right (Finset.disjoint_left.mp hd he), add_zero, le_refl]
      · simp only [g, ite_eq_right he, zero_add]
        split <;> decide
    · rintro (e | ⟨⟩) h
      · rw [choice_balance, choice_supply]
        simp [g]
      · exact (h rfl).elim

end Choice

section Branches
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (L : RoutingNetwork E V A) (R : RoutingNetwork E W B) (M : ℕ)

omit [Fintype V] [Fintype W] [Fintype A] [Fintype B] in
private theorem supply_left (F : Finset (E ⊕ E)) (v : V) :
    ((F.filter fun x => (branches L R M).input x = .inl v).card : ℤ) =
      ((F.toLeft.filter fun e => L.input e = v).card : ℤ) := by
  rw [← Finset.sum_boole, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [branches]

omit [Fintype V] [Fintype W] [Fintype A] [Fintype B] in
private theorem supply_right (F : Finset (E ⊕ E)) (v : W) :
    ((F.filter fun x => (branches L R M).input x = .inr v).card : ℤ) =
      ((F.toRight.filter fun e => R.input e = v).card : ℤ) := by
  rw [← Finset.sum_boole, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [branches]

omit [Fintype V] [Fintype W] in
private theorem balance_left (f : A ⊕ B ⊕ Unit → ℕ) (v : V) :
    MaxFlow.balance (branches L R M).tail (branches L R M).head f (.inl v) =
      MaxFlow.balance L.tail L.head (fun a => f (.inl a)) v +
      (if L.sink = v then (f (.inr (.inr ())) : ℤ) else 0) := by
  simp [MaxFlow.balance, Fintype.sum_sum_type, branches, add_sub_right_comm]

omit [Fintype V] [Fintype W] in
private theorem balance_right (f : A ⊕ B ⊕ Unit → ℕ) (v : W) :
    MaxFlow.balance (branches L R M).tail (branches L R M).head f (.inr v) =
      MaxFlow.balance R.tail R.head (fun b => f (.inr (.inl b))) v -
      (if R.sink = v then (f (.inr (.inr ())) : ℤ) else 0) := by
  simp [MaxFlow.balance, Fintype.sum_sum_type, branches, sub_eq_add_neg]

theorem decode {f : A ⊕ B ⊕ Unit → ℕ} (hf : (branches L R M).Routes F f) :
    L.Routes F.toLeft (fun a => f (.inl a)) ∧
    R.Routes F.toRight (fun b => f (.inr (.inl b))) := by
  constructor
  · refine L.routes_of_ne_sink _ _ (fun a => hf.1 (.inl a)) ?_
    intro v hv
    have h := hf.2 (.inl v)
    rwa [balance_left, ite_eq_right hv, add_zero, supply_left,
      ite_eq_right (by simp [branches]), sub_zero] at h
  · refine R.routes_of_ne_sink _ _ (fun b => hf.1 (.inr (.inl b))) ?_
    intro v hv
    have h := hf.2 (.inr v)
    rwa [balance_right, ite_eq_right hv, sub_zero, supply_right,
      ite_eq_right (by simp [branches, hv]), sub_zero] at h

theorem encode (hM : F.toLeft.card ≤ M) (hl : L.Routable F.toLeft)
    (hr : R.Routable F.toRight) : (branches L R M).Routable F := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  let f : A ⊕ B ⊕ Unit → ℕ := Sum.elim l (Sum.elim r (fun _ => F.toLeft.card))
  refine ⟨f, (branches L R M).routes_of_ne_sink F f ?_ ?_⟩
  · rintro (a | b | ⟨⟩)
    · exact hl.1 a
    · exact hr.1 b
    · exact hM
  · rintro (v | v) hv
    · rw [balance_left, supply_left]
      change MaxFlow.balance L.tail L.head l v +
        (if L.sink = v then (F.toLeft.card : ℤ) else 0) = _
      rw [hl.2 v, sub_add_cancel]
    · have he : R.sink ≠ v := fun h => hv (congrArg Sum.inr h)
      rw [balance_right, supply_right, ite_eq_right he, sub_zero]
      change MaxFlow.balance R.tail R.head r v = _
      rw [hr.2 v, ite_eq_right he, sub_zero]

end Branches

variable [Fintype E] [DecidableEq E]
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]

def left (g : Arc E A B → ℕ) (a : A) : ℕ := Coupling.right g (.inl a)
def right (g : Arc E A B → ℕ) (b : B) : ℕ := Coupling.right g (.inr (.inl b))

/-- A split optimum always decodes to two disjoint choices and concrete
branch routings, and dominates every pair of disjoint routable sets. -/
theorem optimal (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)
    {M : ℕ} (hM : Fintype.card (E ⊕ E) ≤ M) {w : E ⊕ E → ℤ}
    {g : Arc E A B → ℕ} (hg : (network L R M w).Minimizes g) :
    Disjoint (Coupling.selected g).toLeft (Coupling.selected g).toRight ∧
    L.Routes (Coupling.selected g).toLeft (left g) ∧
    R.Routes (Coupling.selected g).toRight (right g) ∧
    ∀ F : Finset (E ⊕ E), Disjoint F.toLeft F.toRight →
      L.Routable F.toLeft → R.Routable F.toRight →
      (∑ x ∈ F, w x) ≤ ∑ x ∈ Coupling.selected g, w x := by
  obtain ⟨hc, hb, h⟩ := Coupling.optimal (choice E) (branches L R M) M w hM g hg
  obtain ⟨hl, hr⟩ := decode L R M hb
  refine ⟨choice_iff.mp ⟨_, hc⟩, hl, hr, fun F hd hL hR => ?_⟩
  exact h F (choice_iff.mpr hd) (encode L R M
    (Finset.card_toLeft_le.trans (F.card_le_univ.trans hM)) hL hR)

end ScaledSplit
end GraphicMI
