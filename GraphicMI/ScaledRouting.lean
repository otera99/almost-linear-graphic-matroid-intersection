module

public import GraphicMI.ScaledPacking
public import GraphicMI.CutBound
public import GraphicMI.Coupling

/-!
# Coverage of scaled routing networks

Every packing satisfies all scaled cut inequalities directly. This avoids
constructing a route one color at a time, and works even for zero capacity.
The decoded candidate need not itself be a packing, so the comparison with
all feasible packings is stated separately from checking the candidate.
-/

public section

namespace GraphicMI.Gates.Realization

variable {V W E O D O' D' : Type*} {G : LGraph V E} {G' : LGraph W E}
  {L : Gates E O D} {R : Gates E O' D'} (H : L.Realization G)
  [Fintype E] [DecidableEq E] [Fintype O] [Fintype D] [DecidableEq O] [DecidableEq D]
  {M k k' : ℕ} {F : Finset E}

include H in
/-- §7.1. Routing uses the same set of gates for every multiplicity. -/
theorem route_packing (hM : F.card ≤ M) (hf : G.Packing k F) :
    (L.network k M).Routable F :=
  H.route_of_rank hM hf.card_le_rank

variable [Fintype O'] [Fintype D'] [DecidableEq O'] [DecidableEq D']

include H in
/-- §7.2. Each feasible packing supplies disjoint, routable choices for the split. -/
theorem route_split (H' : R.Realization G) (hM : F.card ≤ M)
    (hf : G.Packing (k + k') F) :
    ∃ A B, Disjoint A B ∧ A ∪ B = F ∧ (L.network k M).Routable A ∧
      (R.network k' M).Routable B := by
  obtain ⟨A, B, hd, rfl, ha, hb⟩ := LGraph.packing_add_iff.mp hf
  exact ⟨A, B, hd, rfl,
    H.route_packing ((Finset.card_le_card Finset.subset_union_left).trans hM) ha,
    H'.route_packing ((Finset.card_le_card Finset.subset_union_right).trans hM) hb⟩

set_option synthInstance.maxSize 256 in
include H in
/-- §9. The scaled coupled optimum dominates every common feasible set. -/
theorem scaled_optimal (H' : R.Realization G') (hM : Fintype.card E ≤ M)
    {w : E → ℤ} {g : Coupling.Arc E (Arc E O D) (Arc E O' D') → ℕ}
    (hg : (Coupling.network (L.network k M) (R.network k' M) M w).Minimizes g) :
    (L.network k M).Routes (Coupling.selected g) (Coupling.left g) ∧
    (R.network k' M).Routes (Coupling.selected g) (Coupling.right g) ∧
    ∀ I, G.Packing k I → G'.Packing k' I →
      (∑ e ∈ I, w e) ≤ ∑ e ∈ Coupling.selected g, w e := by
  obtain ⟨hl, hr, h⟩ := Coupling.optimal _ _ _ _ hM g hg
  exact ⟨hl, hr, fun I hi hi' =>
    h I (H.route_packing (I.card_le_univ.trans hM) hi)
      (H'.route_packing (I.card_le_univ.trans hM) hi')⟩

end GraphicMI.Gates.Realization
