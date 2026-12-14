module

public import GraphicMI.SplitCertificate

/-!
# Residual reachability in the saved root network

After deleting the return arc, a tight cut is exactly a separating
source side closed under residual arcs. Consequently the reachable
side can be used without searching over cuts or re-solving the flow.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

variable {V A : Type*} (P : CostNetwork V A) (g : A → ℕ) (back : A)

/-- Forward slack and reverse flow, omitting both directions of the return arc. -/
def ResidualStep (x y : V) : Prop :=
  ∃ a ≠ back,
    (P.tail a = x ∧ P.head a = y ∧ g a < P.cap a) ∨
    (P.head a = x ∧ P.tail a = y ∧ 0 < g a)

variable [Fintype A] [DecidableEq V]

theorem tight_iff_closed (hg : P.Circulation g) {S : Finset V}
    (hs : P.head back ∈ S) (ht : P.tail back ∉ S) :
    MaxFlow.cut P.tail P.head P.cap S = g back ↔
      ∀ x ∈ S, ∀ y, P.ResidualStep g back x y → y ∈ S := by
  classical
  let f := fun a =>
    ((if P.tail a ∈ S then (g a : ℤ) else 0) -
      (if P.head a ∈ S then (g a : ℤ) else 0)) +
      (if back = a then (g back : ℤ) else 0)
  let c := fun a => ((if P.tail a ∈ S ∧ P.head a ∉ S then P.cap a else 0 : ℕ) : ℤ)
  have hf : ∑ a, f a = (g back : ℤ) := by
    unfold f
    rw [Finset.sum_add_distrib, ← MaxFlow.balance_sum, Finset.sum_ite_eq]
    simp [hg.2]
  have hc : ∑ a, c a = (MaxFlow.cut P.tail P.head P.cap S : ℤ) := by
    simp [c, MaxFlow.cut]
  have hb : f back = c back := by simp [f, c, hs, ht]
  have hle (a : A) (_ : a ∈ Finset.univ) : f a ≤ c a := by
    by_cases he : back = a
    · exact he ▸ hb.le
    have := hg.1 a
    by_cases hx : P.tail a ∈ S <;> by_cases hy : P.head a ∈ S <;>
      simp [f, c, he, hx, hy, this]
  rw [← Int.ofNat_inj, ← hf, ← hc, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · rintro h _ hx _ ⟨a, ha, (⟨rfl, rfl, hslack⟩ | ⟨rfl, rfl, hflow⟩)⟩ <;>
      by_contra hy <;>
      have he := h a (Finset.mem_univ _) <;>
      simp [f, c, ha.symm, hx, hy] at he <;> omega
  · intro h a _
    by_cases he : back = a
    · exact he ▸ hb
    by_cases hx : P.tail a ∈ S <;> by_cases hy : P.head a ∈ S
    · simp [f, c, he, hx, hy]
    · have heq := le_antisymm (hg.1 a) (Nat.le_of_not_lt fun hlt =>
        hy (h _ hx _ ⟨a, Ne.symm he, .inl ⟨rfl, rfl, hlt⟩⟩))
      simp [f, c, he, hx, hy, heq]
    · have heq := Nat.eq_zero_of_not_pos fun hpos : 0 < g a =>
        hx (h _ hy _ ⟨a, Ne.symm he, .inr ⟨rfl, rfl, hpos⟩⟩)
      simp [f, c, he, hx, hy, heq]
    · simp [f, c, he, hx, hy]

variable [Fintype V]

open Classical in
noncomputable def residualSide : Finset V :=
  Finset.univ.filter (Relation.ReflTransGen (P.ResidualStep g back) (P.head back))

omit [Fintype A] [DecidableEq V] in
theorem mem_residualSide {x : V} : x ∈ P.residualSide g back ↔
    Relation.ReflTransGen (P.ResidualStep g back) (P.head back) x := by
  classical
  simp [residualSide]

/-- The canonical reachable cut is tight and contained in every tight cut. -/
theorem residual_tight (hg : P.Circulation g) {S : Finset V}
    (hs : P.head back ∈ S) (ht : P.tail back ∉ S)
    (he : MaxFlow.cut P.tail P.head P.cap S = g back) :
    let R := P.residualSide g back
    P.head back ∈ R ∧ P.tail back ∉ R ∧
    MaxFlow.cut P.tail P.head P.cap R = g back ∧ R ⊆ S := by
  let R := P.residualSide g back
  have hclosed := (P.tight_iff_closed g back hg hs ht).mp he
  have hsub : R ⊆ S := by
    intro x hx
    have hr := (P.mem_residualSide g back).mp hx
    clear hx
    induction hr with
    | refl => exact hs
    | tail _ h ih => exact hclosed _ ih _ h
  have hs' : P.head back ∈ R := (P.mem_residualSide g back).mpr .refl
  have ht' : P.tail back ∉ R := fun h => ht (hsub h)
  refine ⟨hs', ht', (P.tight_iff_closed g back hg hs' ht').mpr ?_, hsub⟩
  intro x hx y hy
  exact (P.mem_residualSide g back).mpr (((P.mem_residualSide g back).mp hx).tail hy)

end GraphicMI.CostNetwork
