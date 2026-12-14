module

public import GraphicMI.Restart
public import WordRAM.CoinsFresh

/-!
# Exact samplers consuming finite prefixes of the actual coin stream

A successful read reports the consumed bit count. All future reads
start at that position, even when the first read is a rejection loop
with no deterministic bound on the number of iterations.
-/

@[expose] public section
namespace GraphicMI

open MeasureTheory WordRAM
open scoped ENNReal

abbrev Bits := ℕ → Bool

def skipBits (q : ℕ) (ω : Bits) : Bits := fun i => ω (q+i)

theorem measurable_skipBits (q : ℕ) : Measurable (skipBits q) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (q+i))

namespace PrefixSampler

variable {α : Type*} {f : Bits → Option (ℕ × α)}

def event (f : Bits → Option (ℕ × α)) (x : α) : Set Bits :=
  {ω | ∃ q, f ω = some (q, x)}

theorem fiber_depends (hf : PrefixDetermined f) (q : ℕ) (x : α) :
    DependsOn (· ∈ {ω | f ω = some (q, x)}) {i | i < q} := by
  intro ω ω' he
  exact propext ⟨fun h => hf h fun i hi => (he i hi).symm, fun h => hf h fun i hi => he i hi⟩

theorem measurable_fiber (hf : PrefixDetermined f) (q : ℕ) (x : α) :
    MeasurableSet {ω | f ω = some (q, x)} :=
  measurableSet_of_dependsOn_finite (Set.finite_lt_nat q) (fiber_depends hf q x)

theorem measurable_event (hf : PrefixDetermined f) (x : α) :
    MeasurableSet (event f x) := by
  rw [event, Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun q => measurable_fiber hf q x)

/-- Conditioning on the returned value leaves all unread bits fair.
This exact factorization also applies to a partial first stage. -/
theorem fresh (hf : PrefixDetermined f) (x : α) {S : Set Bits} (hs : MeasurableSet S) :
    coins {ω | ∃ q, f ω = some (q,x) ∧ skipBits q ω ∈ S} = coins (event f x) * coins S := by
  let A (q : ℕ) := {ω | f ω = some (q,x)}
  let B (q : ℕ) := skipBits q ⁻¹' S
  have ha (q : ℕ) : MeasurableSet (A q) := measurable_fiber hf q x
  have hb (q : ℕ) : MeasurableSet (B q) := hs.preimage (measurable_skipBits q)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj =>
      hij (congrArg Prod.fst (Option.some.inj (hi.symm.trans hj)))
  have hd' : Pairwise (Function.onFun Disjoint fun q => A q ∩ B q) :=
    fun _ _ h => (hd h).mono Set.inter_subset_left Set.inter_subset_left
  have he : {ω | ∃ q, f ω = some (q,x) ∧ skipBits q ω ∈ S} = ⋃ q, A q ∩ B q := by
    ext ω
    simp [A, B]
  rw [he, event, Set.ofPred_exists, measure_iUnion hd' (fun q => (ha q).inter (hb q)),
    measure_iUnion hd ha, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro q
  have hdep : DependsOn (· ∈ B q) {i | q ≤ i} := by
    intro ω ω' heq
    have hshift : skipBits q ω = skipBits q ω' := funext fun i => heq _ (Nat.le_add_right q i)
    exact congrArg (· ∈ S) hshift
  rw [coins_inter_eq_mul_lt_ge q (fiber_depends hf q x) hdep,
    show coins (B q) = coins S from coins_shift_preimage_eq q hs]

end PrefixSampler

structure PrefixSampler (α : Type*) [Fintype α] where
  read : Bits → Option (ℕ × α)
  determined : PrefixDetermined read
  mass : ∀ x, coins (PrefixSampler.event read x) = (Fintype.card α : ℝ≥0∞)⁻¹

namespace PrefixSampler

variable {α β : Type*} [Fintype α] [Fintype β] (P : PrefixSampler α)

theorem event_disjoint : Pairwise (Function.onFun Disjoint (event P.read)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ω ⟨q, hi⟩ ⟨r, hj⟩
  exact hij (congrArg Prod.snd (Option.some.inj (hi.symm.trans hj)))

theorem done [Nonempty α] :
    ∀ᵐ ω ∂coins, ∃ q x, P.read ω = some (q,x) := by
  have hm := MeasurableSet.iUnion (measurable_event P.determined)
  have hone : coins (⋃ x, event P.read x) = 1 := by
    rw [measure_iUnion P.event_disjoint (measurable_event P.determined), tsum_fintype]
    simp only [P.mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  have h : ∀ᵐ ω ∂coins, ω ∈ ⋃ x, event P.read x := by
    rw [ae_iff]
    change coins (⋃ x, event P.read x)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, hone, tsub_self]
  filter_upwards [h] with ω hω
  obtain ⟨x, q, he⟩ := Set.mem_iUnion.mp hω
  exact ⟨q, x, he⟩

/-- Read the next object from exactly the suffix after the first. -/
def sequence (Q : PrefixSampler β) (ω : Bits) : Option (ℕ × (α × β)) :=
  (P.read ω).bind fun a => (Q.read (skipBits a.1 ω)).map fun b => (a.1 + b.1, (a.2, b.2))

theorem sequence_iff (Q : PrefixSampler β) {ω : Bits} {k : ℕ} {x : α} {y : β} :
    P.sequence Q ω = some (k, (x,y)) ↔
      ∃ q r, P.read ω = some (q,x) ∧ Q.read (skipBits q ω) = some (r,y) ∧ q + r = k := by
  simp only [sequence, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨q,a⟩, ha, ⟨r,b⟩, hb, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨q,r,ha,hb,rfl⟩
  · rintro ⟨q,r,ha,hb,rfl⟩
    exact ⟨(q,x),ha,(r,y),hb,rfl⟩

def pair (Q : PrefixSampler β) : PrefixSampler (α × β) where
  read := P.sequence Q
  determined := by
    rintro ω ω' k ⟨x,y⟩ h heq
    obtain ⟨q,r,ha,hb,rfl⟩ := (P.sequence_iff Q).mp h
    refine (P.sequence_iff Q).mpr ⟨q,r,P.determined ha (fun i hi => heq i (by omega)),
      Q.determined hb (fun i hi => heq (q+i) (by omega)),rfl⟩
  mass := by
    rintro ⟨x,y⟩
    have he : event (P.sequence Q) (x,y) =
        {ω | ∃ q, P.read ω = some (q,x) ∧ skipBits q ω ∈ event Q.read y} := by
      ext ω
      constructor
      · rintro ⟨k,hk⟩
        obtain ⟨q,r,ha,hb,_⟩ := (P.sequence_iff Q).mp hk
        exact ⟨q,ha,r,hb⟩
      · rintro ⟨q,ha,r,hb⟩
        exact ⟨q+r, (P.sequence_iff Q).mpr ⟨q,r,ha,hb,rfl⟩⟩
    rw [he, fresh P.determined x (measurable_event Q.determined y), P.mass, Q.mass,
      Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv] <;> simp

def map (e : α ≃ β) : PrefixSampler β where
  read ω := (P.read ω).map fun p => (p.1, e p.2)
  determined := P.determined.mapVal (fun _ => e)
  mass y := by
    have he : event (fun ω => (P.read ω).map fun p => (p.1, e p.2)) y =
        event P.read (e.symm y) := by
      ext ω
      cases h : P.read ω with
      | none => simp [event, h]
      | some p => simp [event, h, ← e.eq_symm_apply]
    rw [he, P.mass, Fintype.card_congr e]

end PrefixSampler
end GraphicMI
