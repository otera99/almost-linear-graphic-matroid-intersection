module

public import GraphicMI.ScaledEulerSample
import Mathlib.Data.Fintype.EquivFin
public import GraphicMI.Gates

/-!
# Sampling an integral unit route from a scaled route

Close the flow with one arc from the sink to each input. This contracts
the extra return arc and source used in §7.1. Each original flow unit is
accounted for exactly once in the sum over all dyadic samples.
-/

@[expose] public section

namespace GraphicMI

namespace RoutingNetwork

variable {E V A : Type*} [DecidableEq V] [DecidableEq E] [Fintype A] [Fintype E]
  (L : RoutingNetwork E V A)

def closeTail : A ⊕ E → V := Sum.elim L.tail (fun _ => L.sink)

def closeHead : A ⊕ E → V := Sum.elim L.head L.input

def close (F : Finset E) (f : A → ℕ) : A ⊕ E → ℕ :=
  Sum.elim f fun e => if e ∈ F then 1 else 0

theorem close_balance (F : Finset E) (f : A → ℕ) (v : V) :
    MaxFlow.balance L.closeTail L.closeHead (close F f) v = 0 ↔
    MaxFlow.balance L.tail L.head f v =
      ((F.filter fun e => L.input e = v).card : ℤ) - (if L.sink = v then (F.card : ℤ) else 0) := by
  unfold MaxFlow.balance
  rw [Fintype.sum_sum_type]
  have h (p : E → Prop) [DecidablePred p] :
      ∑ e, (if p e then ((if e ∈ F then 1 else 0 : ℕ) : ℤ) else 0) =
        ((F.filter p).card : ℤ) := by
    calc
      _ = ∑ e, if e ∈ F then (if p e then (1 : ℤ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        split_ifs <;> simp
      _ = _ := by rw [← Finset.sum_filter]; simp
  simp only [closeTail, closeHead, close, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_sub_distrib]
  erw [h (fun _ => L.sink = v), h (fun e => L.input e = v)]
  rw [add_eq_zero_iff_eq_neg, neg_sub]
  by_cases hv : L.sink = v <;> simp only [hv, ↓reduceIte, Finset.filter_true,
    Finset.filter_false, Finset.card_empty, Nat.cast_zero] <;> rfl

variable [Fintype V]

/-- A single indexed sample. The same stored vector supplies both the
selected labels and the loads. -/
def sample {n m : ℕ} (ev : V ≃ Fin n) (ea : A ⊕ E ≃ Fin m)
    (F : Finset E) (f : A → ℕ) (r : ℕ) (i : Fin (2 ^ r)) : Finset E × (A → ℕ) :=
  let z := MaxFlow.Euler.Indexed.sample ev ea L.closeTail L.closeHead r (close F f) i
  let g := MaxFlow.Euler.Indexed.get ea z
  (Finset.univ.filter fun e => g (.inr e) = 1, fun a => g (.inl a))

/-- The dyadic sampling guarantee for this indexed output. -/
theorem sample_spec [DecidableEq A] {n m : ℕ} (ev : V ≃ Fin n) (ea : A ⊕ E ≃ Fin m)
    {F : Finset E} {f : A → ℕ} (hf : L.Routes F f) (r : ℕ) :
    let Y := fun i => (L.sample ev ea F f r i).1
    let h := fun i => (L.sample ev ea F f r i).2
    (∀ i, Y i ⊆ F) ∧
    (∀ i v, MaxFlow.balance L.tail L.head (h i) v =
      (((Y i).filter fun e => L.input e = v).card : ℤ) -
        (if L.sink = v then ((Y i).card : ℤ) else 0)) ∧
    (∀ e, ∑ i, (if e ∈ Y i then 1 else 0 : ℕ) = if e ∈ F then 1 else 0) ∧
    (∀ a, ∑ i, h i a = f a) ∧ (∀ i a, 2 ^ r * h i a < f a + 2 ^ r) := by
  let g i := MaxFlow.Euler.Indexed.get ea
    (MaxFlow.Euler.Indexed.sample ev ea L.closeTail L.closeHead r (close F f) i)
  obtain ⟨hg, hsum, hbound⟩ := MaxFlow.Euler.Indexed.sample_spec ev ea
    L.closeTail L.closeHead r (close F f) (fun v => (L.close_balance F f v).mpr (hf.2 v))
  dsimp only
  let Y i := Finset.univ.filter fun e => g i (.inr e) = 1
  let h i (a : A) := g i (.inl a)
  have le (i) (e : E) : g i (.inr e) ≤ if e ∈ F then 1 else 0 := by
    have := Finset.single_le_sum (s := Finset.univ) (f := fun j => g j (.inr e))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact this.trans_eq (hsum (.inr e))
  have eq (i) : close (Y i) (h i) = g i := by
    funext x
    rcases x with a | e
    · rfl
    · change (if e ∈ Y i then 1 else 0) = g i (.inr e)
      have hle := le i e
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at * <;> omega
  refine ⟨?_, ?_, ?_, fun a => hsum (.inl a), fun i a => hbound i (.inl a)⟩
  · intro i e he
    change e ∈ Y i at he
    have hle := le i e
    rw [(Finset.mem_filter.mp he).2] at hle
    by_contra hn
    simp [hn] at hle
  · intro i v
    change MaxFlow.balance L.tail L.head (h i) v =
      (((Y i).filter fun e => L.input e = v).card : ℤ) -
        (if L.sink = v then ((Y i).card : ℤ) else 0)
    rw [← L.close_balance, eq]
    exact hg _ _
  · intro e
    change ∑ i, close (Y i) (h i) (.inr e) = close F f (.inr e)
    simp only [eq]
    exact hsum (.inr e)

/-- Dyadic sample counts of the routed labels and all arc loads. -/
theorem route_samples {F : Finset E} {f : A → ℕ} (hf : L.Routes F f) (r : ℕ) :
    ∃ (Y : Fin (2 ^ r) → Finset E) (h : Fin (2 ^ r) → A → ℕ),
      (∀ i, Y i ⊆ F) ∧
      (∀ i v, MaxFlow.balance L.tail L.head (h i) v =
        (((Y i).filter fun e => L.input e = v).card : ℤ) -
          (if L.sink = v then ((Y i).card : ℤ) else 0)) ∧
      (∀ e, ∑ i, (if e ∈ Y i then 1 else 0 : ℕ) = if e ∈ F then 1 else 0) ∧
      (∀ a, ∑ i, h i a = f a) ∧ (∀ i a, 2 ^ r * h i a < f a + 2 ^ r) := by
  classical
  let ev := Fintype.equivFin V
  let ea := Fintype.equivFin (A ⊕ E)
  exact ⟨fun i => (L.sample ev ea F f r i).1, fun i => (L.sample ev ea F f r i).2,
    L.sample_spec ev ea hf r⟩

end RoutingNetwork

namespace Gates

variable {E O D : Type*} [DecidableEq E] [DecidableEq O] [DecidableEq D]
  [Fintype E] [Fintype O] [Fintype D] {N : Gates E O D}

/-- The computed route respects the unit capacities when the rounding
denominator is at least the scale. -/
theorem unit_sample_spec {n m : ℕ} (ev : Node E O D ≃ Fin n) (ea : Arc E O D ⊕ E ≃ Fin m)
    {d M r : ℕ} {F : Finset E} {f : Arc E O D → ℕ}
    (hf : (N.network d M).Routes F f) (hr : d ≤ 2 ^ r) :
    let Y := fun i => ((N.network d M).sample ev ea F f r i).1
    let h := fun i => ((N.network d M).sample ev ea F f r i).2
    (∀ i, Y i ⊆ F) ∧ (∀ i, (N.network 1 M).Routes (Y i) (h i)) ∧
    (∀ e, ∑ i, (if e ∈ Y i then 1 else 0 : ℕ) = if e ∈ F then 1 else 0) ∧
    (∀ a, ∑ i, h i a = f a) := by
  let h := fun i => ((N.network d M).sample ev ea F f r i).2
  obtain ⟨hsub, hbal, hc, hsum, hle⟩ := RoutingNetwork.sample_spec _ ev ea hf r
  refine ⟨hsub, fun i => ⟨?_, hbal i⟩, hc, hsum⟩
  rintro (a | a)
  · have hu : f (.inl a) ≤ d := hf.1 (.inl a)
    change h i (.inl a) ≤ 1
    by_contra! hn
    have hb := Nat.mul_le_mul_left (2 ^ r) (show 2 ≤ h i (.inl a) by omega)
    have : 2 ^ r * h i (.inl a) < f (.inl a) + 2 ^ r := hle i (.inl a)
    omega
  · have hh := Finset.single_le_sum (s := Finset.univ) (f := fun j => h j (.inr a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (hh.trans_eq (hsum (.inr a))).trans (hf.1 (.inr a))

/-- Each sample is a unit routing. Counts retain the individual output
loads needed for the scaled exchange inequality. -/
theorem unit_samples {d M r : ℕ} {F : Finset E} {f : Arc E O D → ℕ}
    (hf : (N.network d M).Routes F f) (hr : d ≤ 2 ^ r) :
    ∃ (Y : Fin (2 ^ r) → Finset E) (h : Fin (2 ^ r) → Arc E O D → ℕ),
      (∀ i, Y i ⊆ F) ∧ (∀ i, (N.network 1 M).Routes (Y i) (h i)) ∧
      (∀ e, ∑ i, (if e ∈ Y i then 1 else 0 : ℕ) = if e ∈ F then 1 else 0) ∧
      (∀ a, ∑ i, h i a = f a) := by
  let ev := Fintype.equivFin (Node E O D)
  let ea := Fintype.equivFin (Arc E O D ⊕ E)
  let sample := (N.network d M).sample ev ea F f r
  exact ⟨fun i => (sample i).1, fun i => (sample i).2, unit_sample_spec ev ea hf hr⟩

end Gates
end GraphicMI
