module

public import GraphicMI.CouplingBasic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coupling two routing networks (Lemma 22)

All arcs of the left network are reversed. A label arc joins the two inputs,
and a return arc goes from the right sink to the left sink. Conservation on
the left half determines the flow on the return arc. Neither acyclicity nor
injectivity of the two input maps is needed.
-/

@[expose] public section

namespace GraphicMI.Coupling

variable {E V W A B : Type*}

abbrev Arc (E A B : Type*) := A ⊕ B ⊕ E ⊕ Unit

def label (e : E) : Arc E A B := .inr (.inr (.inl e))

def back : Arc E A B := .inr (.inr (.inr PUnit.unit))

def network (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)
    (M : ℕ) (w : E → ℤ) : CostNetwork (V ⊕ W) (Arc E A B) where
  tail := Sum.elim (fun a => .inl (L.head a)) (Sum.elim (fun b => .inr (R.tail b))
    (Sum.elim (fun e => .inl (L.input e)) (fun _ => .inr R.sink)))
  head := Sum.elim (fun a => .inl (L.tail a)) (Sum.elim (fun b => .inr (R.head b))
    (Sum.elim (fun e => .inr (R.input e)) (fun _ => .inl L.sink)))
  cap := Sum.elim L.cap (Sum.elim R.cap (Sum.elim (fun _ => 1) (fun _ => M)))
  cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun e => -w e) (fun _ => 0)))

/-- Restrict a coupled flow to its left arcs, in the original orientation. -/
def left (g : Arc E A B → ℕ) (a : A) := g (.inl a)

def right (g : Arc E A B → ℕ) (b : B) := g (.inr (.inl b))

def selected [Fintype E] (g : Arc E A B → ℕ) : Finset E :=
  Finset.univ.filter fun e => g (label e) = 1

/-- Combine the two routing witnesses on a common set. -/
def assemble [DecidableEq E] (F : Finset E) (f : A → ℕ) (h : B → ℕ) : Arc E A B → ℕ :=
  Sum.elim f (Sum.elim h (Sum.elim (fun e => if e ∈ F then 1 else 0) (fun _ => F.card)))

variable [Fintype E]

@[simp] theorem mem_selected {g : Arc E A B → ℕ} {e : E} :
    e ∈ selected g ↔ g (label e) = 1 := by simp [selected]

@[simp] theorem selected_assemble [DecidableEq E] (F : Finset E) (f : A → ℕ) (h : B → ℕ) :
    selected (assemble F f h) = F := by
  ext e
  by_cases he : e ∈ F <;> simp [assemble, label, he]

private theorem supply [DecidableEq V] (input : E → V) (g : Arc E A B → ℕ)
    (unit : ∀ e, g (label e) ≤ 1) (v : V) :
    (∑ e, if input e = v then (g (label e) : ℤ) else 0) =
      (((selected g).filter fun e => input e = v).card : ℤ) := by
  rw [← Finset.sum_boole, selected, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := unit e
  split_ifs <;> omega

variable [Fintype A] [Fintype B]
variable (L : RoutingNetwork E V A) (R : RoutingNetwork E W B) (M : ℕ) (w : E → ℤ)

theorem value_eq (g : Arc E A B → ℕ) (unit : ∀ e, g (label e) ≤ 1) :
    (network L R M w).value g = -∑ e ∈ selected g, w e := by
  simp only [CostNetwork.value, Fintype.sum_sum_type, network,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [selected, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  change -w e * (g (label e) : ℤ) = _
  have := unit e
  rcases Nat.eq_zero_or_pos (g (label e)) with h | h
  · simp [h]
  · simp [show g (label e) = 1 by omega]

variable [DecidableEq V] [DecidableEq W]

theorem balance_left (g : Arc E A B → ℕ) (unit : ∀ e, g (label e) ≤ 1) (v : V) :
    MaxFlow.balance (network L R M w).tail (network L R M w).head g (.inl v) =
      (((selected g).filter fun e => L.input e = v).card : ℤ) -
        (if L.sink = v then (g back : ℤ) else 0) - MaxFlow.balance L.tail L.head (left g) v := by
  rw [← supply L.input g unit v]
  simp [MaxFlow.balance, Fintype.sum_sum_type, network, back, label,
    left, Finset.sum_sub_distrib]
  omega

theorem balance_right (g : Arc E A B → ℕ) (unit : ∀ e, g (label e) ≤ 1) (v : W) :
    MaxFlow.balance (network L R M w).tail (network L R M w).head g (.inr v) =
      MaxFlow.balance R.tail R.head (right g) v -
        (((selected g).filter fun e => R.input e = v).card : ℤ) +
        (if R.sink = v then (g back : ℤ) else 0) := by
  rw [← supply R.input g unit v]
  simp [MaxFlow.balance, Fintype.sum_sum_type, network, back, label,
    right, Finset.sum_sub_distrib]
  omega

theorem assemble_circulation [DecidableEq E] (F : Finset E) (f : A → ℕ) (h : B → ℕ)
    (hF : F.card ≤ M) (hf : L.Routes F f) (hh : R.Routes F h) :
    (network L R M w).Circulation (assemble F f h) := by
  have unit (e : E) : assemble F f h (label e) ≤ 1 := by
    change (if e ∈ F then 1 else 0) ≤ (1 : ℕ)
    split <;> decide
  constructor
  · rintro (a | b | e | ⟨⟩)
    · exact hf.1 a
    · exact hh.1 b
    · exact unit e
    · exact hF
  · rintro (v | v)
    · rw [balance_left L R M w _ unit, selected_assemble]
      change _ - (if L.sink = v then (F.card : ℤ) else 0) - MaxFlow.balance L.tail L.head f v = 0
      rw [hf.2 v, sub_self]
    · rw [balance_right L R M w _ unit, selected_assemble]
      change MaxFlow.balance R.tail R.head h v - _ + (if R.sink = v then (F.card : ℤ) else 0) = 0
      rw [hh.2 v]
      omega

variable [Fintype V]

theorem back_eq_card (g : Arc E A B → ℕ) (hg : (network L R M w).Circulation g) :
    g back = (selected g).card := by
  have unit (e : E) : g (label e) ≤ 1 := hg.1 (label e)
  have hsum : ∑ v, MaxFlow.balance L.tail L.head (left g) v = 0 := by
    rw [MaxFlow.balance_sum]
    simp
  have hbal (v : V) :
      MaxFlow.balance L.tail L.head (left g) v =
        (((selected g).filter fun e => L.input e = v).card : ℤ) -
          (if L.sink = v then (g back : ℤ) else 0) :=
    (sub_eq_zero.mp ((balance_left L R M w g unit v).symm.trans (hg.2 _))).symm
  simp only [hbal, Finset.sum_sub_distrib, MaxFlow.sum_supply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.filter_true] at hsum
  omega

/-- Lemma 22(i). The witnesses are the actual restrictions of the circulation. -/
theorem decode (g : Arc E A B → ℕ) (hg : (network L R M w).Circulation g) :
    L.Routes (selected g) (left g) ∧ R.Routes (selected g) (right g) ∧
      (network L R M w).value g = -∑ e ∈ selected g, w e := by
  have unit (e : E) : g (label e) ≤ 1 := hg.1 (label e)
  have hb := back_eq_card L R M w g hg
  refine ⟨⟨fun a => hg.1 (.inl a), ?_⟩, ⟨fun b => hg.1 (.inr (.inl b)), ?_⟩,
    value_eq L R M w g unit⟩
  · intro v
    have h := hg.2 (.inl v)
    rw [balance_left L R M w g unit, hb] at h
    omega
  · intro v
    have h := hg.2 (.inr v)
    rw [balance_right L R M w g unit, hb] at h
    omega

/-- Lemma 22(ii). The return capacity only needs to accommodate the chosen set. -/
theorem encode (F : Finset E) (hF : F.card ≤ M) (hf : L.Routable F) (hh : R.Routable F) :
    ∃ g, (network L R M w).Circulation g ∧ selected g = F ∧
      (network L R M w).value g = -∑ e ∈ F, w e := by
  classical
  obtain ⟨f, hf⟩ := hf
  obtain ⟨h, hh⟩ := hh
  have hg := assemble_circulation L R M w F f h hF hf hh
  refine ⟨_, hg, selected_assemble F f h, ?_⟩
  rw [(decode L R M w _ hg).2.2, selected_assemble]

/-- The optimum circulation dominates every simultaneous routing. -/
theorem optimal (hM : Fintype.card E ≤ M)
    (g : Arc E A B → ℕ) (hg : (network L R M w).Minimizes g) :
    L.Routes (selected g) (left g) ∧ R.Routes (selected g) (right g) ∧
      ∀ F, L.Routable F → R.Routable F → (∑ e ∈ F, w e) ≤ ∑ e ∈ selected g, w e := by
  obtain ⟨hl, hr, cost⟩ := decode L R M w g hg.1
  refine ⟨hl, hr, ?_⟩
  intro F hf hh
  obtain ⟨g', hg', _, cost'⟩ := encode L R M w F (F.card_le_univ.trans hM) hf hh
  have h := hg.2 g' hg'
  rw [cost, cost'] at h
  exact neg_le_neg_iff.mp h

end GraphicMI.Coupling
