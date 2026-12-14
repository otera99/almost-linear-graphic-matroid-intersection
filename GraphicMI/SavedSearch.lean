module

public import GraphicMI.BudgetTrial
public import GraphicMI.SavedRank

/-!
# Binary search with the rank test set of the observed lower endpoint

The output carries the forests at both endpoints, the tight edge set,
and a dense component of that very edge set. The only combinatorial
oracle requirements are correct successful answers, their rank
witnesses, and a failure bound. No completed oracle is constructed.
-/

@[expose] public section

namespace GraphicMI.LGraph

variable {V E Ω : Type*} [Fintype E] [DecidableEq E] {N b : ℕ} {G : LGraph V E}

structure SavedArborOutput (G : LGraph V E) extends G.ArborOutput where
  lower : G.Packed (budget - 1)
  test : Finset E

def SavedArborOutput.Valid [Fintype V] [DecidableEq V] (out : G.SavedArborOutput) : Prop :=
  ArborOutput.Valid G out.toArborOutput ∧
  out.lower.labels.card = Fintype.card E - out.test.card + (out.budget - 1) * G.rank out.test ∧
  (0 < Fintype.card E → out.witness ∈ G.parts out.test ∧ out.lower.labels.card < Fintype.card E)

variable [Fintype Ω]

structure Informed (G : LGraph V E) (Ω : Type*) [Fintype Ω] (N b : ℕ) where
  query : Ω → (j : ℕ) → Option (G.Packed j)
  maximum : ∀ τ {j} {B : G.Packed j}, query τ j = some B → G.MaximumPacking j B.labels
  rank : ∀ τ {j} {B : G.Packed j}, query τ j = some B → G.SavedRank j B.labels.card
  risk : Risk (N ^ (b+1)) N (fun τ => ¬∀ j, j ≤ N → query τ j ≠ none)

namespace Informed

variable (Q : G.Informed Ω N b)

def labels (τ : Ω) (j : ℕ) := ((Q.query τ j).map Packed.labels).getD ∅

def result (τ : Ω) := arborRun (Q.labels τ)

theorem bounds (τ : Ω) :
    let r := Q.result τ
    r.hi ≤ Fintype.card E ∧
    (r.hi = Fintype.card E ∨ (Q.labels τ r.hi).card = Fintype.card E) ∧
    (0 < Fintype.card E → (Q.labels τ (r.hi - 1)).card < Fintype.card E) ∧
    r.queries.length ≤ Nat.clog 2 (Fintype.card E) := by
  by_cases hm : 0 < Fintype.card E
  · have hz : Q.labels τ 0 = ∅ := by
      unfold labels
      cases he : Q.query τ 0 with
      | none => rfl
      | some B => exact packing_zero_iff.mp B.blocks.packing
    have hs := BudgetSearch.run_spec (coverTest (Q.labels τ))
      (L := fun j => (Q.labels τ j).card < Fintype.card E)
      (R := fun j => j ≤ Fintype.card E ∧
        (j = Fintype.card E ∨ (Q.labels τ j).card = Fintype.card E))
      (by simpa [hz] using hm) ⟨le_rfl, .inl rfl⟩ hm (by
        intro j _ hlt
        simp only [coverTest, decide_eq_true_eq]
        split
        · exact ⟨hlt.le, .inr ‹_›⟩
        · exact lt_of_le_of_ne (Q.labels τ j).card_le_univ ‹_›)
    refine ⟨hs.upper.1, hs.upper.2, fun _ => ?_, hs.calls⟩
    dsimp only [result, arborRun]
    rw [hs.adjacent, Nat.add_sub_cancel]
    exact hs.lower
  · have hz := Nat.eq_zero_of_not_pos hm
    simp [result, arborRun, BudgetSearch.run, hz, BudgetSearch.search]

variable [Fintype V] [DecidableEq V] (hg : G.Loopless)

noncomputable def report (τ : Ω)
    {B : G.Packed (Q.result τ).hi} {C : G.Packed ((Q.result τ).hi - 1)}
    (_ : Q.query τ (Q.result τ).hi = some B)
    (hc : Q.query τ ((Q.result τ).hi - 1) = some C) : G.SavedArborOutput :=
  let R := Q.rank τ hc
  let U := if hh : C.labels.card < Fintype.card E then (R.witness hg hh).val else ∅
  ⟨⟨(Q.result τ).hi, B, U⟩, C, R.test⟩

theorem report_valid (τ : Ω)
    {B : G.Packed (Q.result τ).hi} {C : G.Packed ((Q.result τ).hi - 1)}
    (hb : Q.query τ (Q.result τ).hi = some B)
    (hc : Q.query τ ((Q.result τ).hi - 1) = some C) :
    (Q.report hg τ hb hc).Valid := by
  obtain ⟨hsize, hu, hl, _⟩ := Q.bounds τ
  have full : B.labels = Finset.univ := by
    apply Finset.eq_univ_of_card
    rcases hu with hu | hu
    · have hp : G.Packing (Q.result τ).hi Finset.univ := by rw [hu]; exact G.packing_singletons hg
      have h := (Q.maximum τ hb).2 _ hp
      rw [Finset.card_univ] at h
      exact le_antisymm B.labels.card_le_univ h
    · simpa only [labels, hb, Option.map_some, Option.getD_some] using hu
  let R := Q.rank τ hc
  have wit (hm : 0 < Fintype.card E) :
      (Q.report hg τ hb hc).witness ∈ G.parts R.test ∧
      G.Dense ((Q.result τ).hi - 1) (Q.report hg τ hb hc).witness ∧
      C.labels.card < Fintype.card E := by
    have hh : C.labels.card < Fintype.card E := by
      simpa only [labels, hc, Option.map_some, Option.getD_some] using hl hm
    have hw := (R.witness hg hh).property
    simp only [report, dite_eq_left hh]
    exact ⟨hw.1, hw.2, hh⟩
  refine ⟨⟨full, ?_, fun hm => (wit hm).2.1⟩, R.tight C.blocks.packing,
    fun hm => ⟨(wit hm).1, (wit hm).2.2⟩⟩
  intro j hp
  change (Q.result τ).hi ≤ j
  by_contra! hlt
  exact (wit (by omega)).2.1.obstruction (hp.mono_budget (by omega))

def Ready (τ : Ω) : Prop :=
  let r := Q.result τ
  ∀ j ∈ r.hi :: (r.hi - 1) :: r.queries, Q.query τ j ≠ none

open Classical in
/-- Retry if any observed call rejects, including the final child checks. -/
noncomputable def attempt (τ : Ω) : Option G.SavedArborOutput :=
  if h : Q.Ready τ then
    let r := Q.result τ
    let hb := Option.isSome_iff_ne_none.mpr (h r.hi (by simp [r]))
    let hc := Option.isSome_iff_ne_none.mpr (h (r.hi - 1) (by simp [r]))
    some (Q.report hg τ (Option.some_get hb).symm (Option.some_get hc).symm)
  else none

theorem exact (τ : Ω) {out : G.SavedArborOutput}
    (h : Q.attempt hg τ = some out) : out.Valid := by
  unfold attempt at h
  split at h
  · obtain rfl := Option.some.inj h
    exact Q.report_valid hg τ _ _
  · contradiction

theorem guarantee [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hn : Fintype.card E ≤ N) (hN : 2 ≤ N) (hb : 0 < b) :
    Restart.Guarantee (Q.attempt hg) SavedArborOutput.Valid (N ^ b) := by
  refine Restart.guarantee _ _ (hN.trans (Nat.le_pow hb)) (fun τ _ h => Q.exact hg τ h) ?_
  have ready (τ : Ω) (ht : ∀ j, j ≤ N → Q.query τ j ≠ none) : Q.Ready τ := by
    have hs := (Q.bounds τ).1
    intro j hj
    apply ht j
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    exact (BudgetSearch.query_bound (coverTest (Q.labels τ)) _ j hj).2.le.trans hn
  have h := Risk.iff_count.mp (Q.risk.mono (P := _) (Q := fun τ => Q.attempt hg τ = none)
    (fun τ hfail ht => by simp [attempt, ready τ ht] at hfail))
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm N] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

end Informed
end GraphicMI.LGraph
