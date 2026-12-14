module

public import GraphicMI.ReturnCut
public import GraphicMI.ScaledSplit
public import GraphicMI.DenseSet
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The rank certificate of the final root split

The implemented split network has a unit arc for each choice. If a
choice arc leaves the cut we charge its unit to its label, just as if
the choice vertex had been moved outside. Consequently the test set J
is precisely the labels with both branch inputs inside. The bridge
between the two branch sinks cannot cross a deficient cut.
-/

@[expose] public section

namespace GraphicMI

namespace ScaledSplit

variable {E V W A B : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq W]
  (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)
  (S : Finset ((E ⊕ Unit) ⊕ V ⊕ W))

private def charge (e : E) : ℕ :=
  (if Sum.inl (Sum.inl e) ∉ S then 1 else 0) +
  (if Sum.inl (Sum.inl e) ∈ S ∧ Sum.inr (Sum.inl (L.input e)) ∉ S then 1 else 0) +
  (if Sum.inl (Sum.inl e) ∈ S ∧ Sum.inr (Sum.inr (R.input e)) ∉ S then 1 else 0)

def testSet : Finset E := Finset.univ.filter fun e =>
  L.input e ∈ S.toRight.toLeft ∧ R.input e ∈ S.toRight.toRight

private theorem charge_bound :
    Fintype.card E - (testSet L R S).card ≤ ∑ e, charge L R S e := by
  apply Nat.sub_le_iff_le_add.mpr
  rw [testSet, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : Fintype.card E = ∑ _ : E, 1 := by simp
  rw [h]
  apply Finset.sum_le_sum
  intro e _
  simp only [charge, Finset.mem_toLeft, Finset.mem_toRight]
  split_ifs <;> first | omega | grind

variable [Fintype A] [Fintype B]

private theorem cut_cost {M : ℕ} {w : E ⊕ E → ℤ}
    (hs : .inl (.inr ()) ∈ S) (ht : .inr (.inr R.sink) ∉ S) :
    let P := network L R M w
    MaxFlow.cut P.tail P.head P.cap S =
      (∑ e, charge L R S e) +
      MaxFlow.cut L.tail L.head L.cap S.toRight.toLeft +
      MaxFlow.cut R.tail R.head R.cap S.toRight.toRight +
      (if L.sink ∈ S.toRight.toLeft then M else 0) := by
  simp [MaxFlow.cut, network, Coupling.network, choice, branches,
    Fintype.sum_sum_type, hs, ht, charge, Finset.sum_add_distrib, -Finset.sum_boole]
  ac_rfl

/-- A small split cut projects to cuts on both branches. -/
theorem project_cut {M : ℕ} {w : E ⊕ E → ℤ}
    (hs : .inl (.inr ()) ∈ S) (ht : .inr (.inr R.sink) ∉ S)
    (hc : let P := network L R M w; MaxFlow.cut P.tail P.head P.cap S < M) :
    let P := network L R M w
    let X := S.toRight.toLeft
    let Y := S.toRight.toRight
    L.sink ∉ X ∧ R.sink ∉ Y ∧
    Fintype.card E - (testSet L R S).card +
      MaxFlow.cut L.tail L.head L.cap X + MaxFlow.cut R.tail R.head R.cap Y ≤
      MaxFlow.cut P.tail P.head P.cap S := by
  dsimp only at hc ⊢
  rw [cut_cost L R S hs ht] at hc ⊢
  have hx : L.sink ∉ S.toRight.toLeft := by
    intro h
    rw [ite_eq_left h] at hc
    omega
  rw [ite_eq_right hx, Nat.add_zero]
  exact ⟨hx, by simpa using ht,
    Nat.add_le_add_right (Nat.add_le_add_right (charge_bound L R S) _) _⟩

end ScaledSplit

end GraphicMI
