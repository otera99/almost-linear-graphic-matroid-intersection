module

public import GraphicMI.AdaptiveSearch
public import GraphicMI.SavedSearch

/-!
# Endpoint reports for the adaptive arboricity search

The right endpoint provides the partition and the left endpoint retains
the actual rank witness. Evaluating the search on any fixed table gives
exactly the result of the informed attempt on that table.
-/

@[expose] public section

namespace GraphicMI.LGraph
open Adaptive

variable {V E Ω ι : Type*} {T : ι → Type*} [Fintype E] [DecidableEq E]
  {N b : ℕ} {G : LGraph V E}

structure Endpoint (G : LGraph V E) [Fintype E] (k : ℕ) where
  packed : G.Packed k
  saved : G.SavedRank k packed.labels.card

def Endpoint.cover (G : LGraph V E) (k : ℕ) (x : Option (G.Endpoint k)) : Bool :=
  decide (((x.map (fun p : G.Endpoint k => p.packed.labels)).getD ∅).card = Fintype.card E)

variable [Fintype Ω] (Q : G.Informed Ω N b) (τ : Ω)

namespace Informed

noncomputable def endpoint (k : ℕ) : Option (G.Endpoint k) :=
  match h : Q.query τ k with
  | none => none
  | some B => some ⟨B,Q.rank τ h⟩

theorem endpoint_none {k : ℕ} (h : Q.query τ k = none) : Q.endpoint τ k = none := by
  unfold endpoint
  split <;> grind

theorem endpoint_some {k : ℕ} {B : G.Packed k} (h : Q.query τ k = some B) :
    Q.endpoint τ k = some ⟨B,Q.rank τ h⟩ := by
  unfold endpoint
  split
  · grind
  next B' he =>
    obtain rfl := Option.some.inj (he.symm.trans h)
    rfl

theorem endpoint_ne (k : ℕ) : Q.endpoint τ k ≠ none ↔ Q.query τ k ≠ none := by
  cases h : Q.query τ k with
  | none => simp [Q.endpoint_none τ h]
  | some => simp [Q.endpoint_some τ h]

theorem endpoint_test (k : ℕ) :
    Endpoint.cover G k (Q.endpoint τ k) = coverTest (Q.labels τ) k := by
  cases h : Q.query τ k with
  | none => simp [Endpoint.cover,Q.endpoint_none τ h,coverTest,labels,h]
  | some => simp [Endpoint.cover,Q.endpoint_some τ h,coverTest,labels,h]

theorem adjacent : (Q.result τ).lo = (Q.result τ).hi - 1 := by
  by_cases hm : 0 < Fintype.card E
  · have hs := BudgetSearch.run_spec (coverTest (Q.labels τ))
      (L := fun _ => True) (R := fun _ => True) trivial trivial hm (fun _ _ _ => by simp)
    rw [show (Q.result τ).hi = (Q.result τ).lo + 1 from hs.adjacent,Nat.add_sub_cancel]
  · simp [result,arborRun,BudgetSearch.run,BudgetSearch.search,Nat.eq_zero_of_not_pos hm]

variable [Fintype V] [DecidableEq V] (hg : G.Loopless)

noncomputable def assemble (k : ℕ) (a : Option (G.Endpoint (k-1)))
    (b : Option (G.Endpoint k)) : Option G.SavedArborOutput :=
  match a,b with
  | some p,some q =>
    let U := if hh : p.packed.labels.card < Fintype.card E then
      (p.saved.witness hg hh).val else ∅
    some ⟨⟨k,q.packed,U⟩,p.packed,p.saved.test⟩
  | _,_ => none

noncomputable def finish (l r : ℕ) (a : Option (G.Endpoint l)) (b : Option (G.Endpoint r)) :=
  if h : l = r-1 then assemble hg r (h ▸ a) b else none

theorem finish_eq (k : ℕ) :
    finish hg (k-1) k (Q.endpoint τ (k-1)) (Q.endpoint τ k) =
      assemble hg k (Q.endpoint τ (k-1)) (Q.endpoint τ k) := by simp [finish]

open Classical in
theorem attempt_eq :
    let r := Q.result τ
    Q.attempt hg τ =
      if ∀ k ∈ r.queries, Q.query τ k ≠ none then
        finish hg r.lo r.hi (Q.endpoint τ r.lo) (Q.endpoint τ r.hi) else none := by
  dsimp only
  rw [Q.adjacent τ,Q.finish_eq τ hg]
  unfold attempt
  by_cases hr : Q.Ready τ
  · rw [dite_eq_left hr,ite_eq_left (show ∀ k ∈ (Q.result τ).queries, Q.query τ k ≠ none from
      fun k hk => hr k (by simp [hk]))]
    have hb := Option.isSome_iff_ne_none.mpr (hr (Q.result τ).hi (by simp))
    have hc := Option.isSome_iff_ne_none.mpr (hr ((Q.result τ).hi-1) (by simp))
    rw [Q.endpoint_some τ (Option.some_get hb).symm,Q.endpoint_some τ (Option.some_get hc).symm]
    rfl
  · rw [dite_eq_right hr]
    split
    next hint =>
      by_cases ha : Q.query τ ((Q.result τ).hi-1) = none
      · rw [Q.endpoint_none τ ha]; rfl
      have hb : Q.query τ (Q.result τ).hi = none := by
        by_contra hn
        exact hr (by simp [Ready,ha,hn]; exact hint)
      rw [Q.endpoint_none τ hb]
      cases Q.endpoint τ ((Q.result τ).hi-1) <;> rfl
    next => rfl

theorem search_eq (ask : (k : ℕ) → Tree T (Option (G.Endpoint k))) (σ : Table T)
    (he : ∀ k, (ask k).eval σ = Q.endpoint τ k) :
    (Search.run ask (Endpoint.cover G) (finish hg) (Fintype.card E)).eval σ = Q.attempt hg τ := by
  have hp : Search.passes ask (Endpoint.cover G) σ = coverTest (Q.labels τ) := by
    funext k
    exact (congrArg (Endpoint.cover G k) (he k)).trans (Q.endpoint_test τ k)
  rw [Search.run_eval, hp,Q.attempt_eq τ]
  simp only [Search.answer,Search.ready,he,endpoint_ne,result,arborRun]
  congr 1

end Informed
end GraphicMI.LGraph
