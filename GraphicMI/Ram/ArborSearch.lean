module

public import GraphicMI.Ram.ArborChain
public import GraphicMI.Ram.FreshBoundary

/-! Binary search with a fixed family of packing procedures. A maximum
packing fills every edge exactly when the budget is feasible. Hence the
choice between two fresh subproblems is the same for every successful
answer. On rejection the algorithm stops reading immediately. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Arbor
open WordRAM Sampling
open scoped ENNReal
open Classical

variable {m n t l r q : ℕ} {G : LGraph (Fin n) (Fin m)}
    (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost)
    {ω : Bits} {Z : Option (Boundary G)}

def Good : Prop := ∀ k ≤ m, ∀ σ p Y, (Q k).read σ = some (p,some Y) →
  G.MaximumPacking k Y.labels

def finish (r : ℕ) : Attempt (Boundary G) :=
  (Q (r-1)).chain (Q r) (fun x y => ⟨r,x,y⟩)

noncomputable def ticket (r : ℕ) : Cost :=
  fun ω => bill (r-1) ω + bill r ((Q (r-1)).suffix ω)

noncomputable def go : ℕ → ℕ → ℕ → Attempt (Boundary G)
  | 0,_,r => finish Q r
  | t+1,l,r =>
    if l+1 < r then
      (Q ((l+r)/2)).chain
        (if G.Packing ((l+r)/2) Finset.univ then go t l ((l+r)/2) else go t ((l+r)/2) r)
        (fun _ y => y)
    else finish Q r

noncomputable def fare : ℕ → ℕ → ℕ → Cost
  | 0,_,r => ticket Q bill r
  | t+1,l,r =>
    if l+1 < r then
      fun ω => bill ((l+r)/2) ω +
        (if G.Packing ((l+r)/2) Finset.univ then fare t l ((l+r)/2) else fare t ((l+r)/2) r)
          ((Q ((l+r)/2)).suffix ω)
    else ticket Q bill r

@[simp] theorem go_zero (l r : ℕ) : go Q 0 l r = finish Q r := rfl
@[simp] theorem fare_zero (l r : ℕ) : fare Q bill 0 l r = ticket Q bill r := rfl

theorem go_stop (h : ¬l+1 < r) : go Q (t+1) l r = finish Q r := by
  rw [go,ite_eq_right h]

theorem fare_stop (h : ¬l+1 < r) : fare Q bill (t+1) l r = ticket Q bill r := by
  rw [fare,ite_eq_right h]

theorem finish_iff :
    (finish Q r).read ω = some (q,Z) ↔
      ∃ u B, (Q (r-1)).read ω = some (u,B) ∧
        match B with
        | none => q = u ∧ Z = none
        | some Y => ∃ v R, q = u+v ∧ (Q r).read (skipBits u ω) = some (v,R) ∧
            Z = R.map (fun y => (⟨r,Y,y⟩ : Boundary G)) :=
  by
    rw [finish,Attempt.chain_iff]
    refine exists_congr fun _ => exists_congr fun x => ?_
    cases x <;> rfl

theorem ticket_le (r : ℕ) (ω : Bits) : bill (r-1) ω ≤ ticket Q bill r ω :=
  le_self_add

theorem ticket_eq {u : ℕ} {B : Option (G.Packed (r-1))}
    (h : (Q (r-1)).read ω = some (u,B)) :
    ticket Q bill r ω = bill (r-1) ω + bill r (skipBits u ω) := by
  rw [ticket,(Q _).suffix_read h]

theorem fare_le (t : ℕ) (h : l+1 < r) (ω : Bits) :
    bill ((l+r)/2) ω ≤ fare Q bill (t+1) l r ω := by
  rw [fare,ite_eq_left h]
  exact le_self_add

theorem entire {k : ℕ} {Y : G.Packed k} (h : G.MaximumPacking k Y.labels) :
    G.Packing k Finset.univ ↔ Y.labels.card = m := by
  constructor
  · intro hv
    exact le_antisymm (Y.labels.card_le_univ.trans_eq (by simp)) (by simpa using h.2 _ hv)
  · intro he
    rw [← Finset.eq_univ_of_card Y.labels (by simpa using he)]
    exact h.1

theorem go_iff (hgood : Good Q) (hr : r ≤ m) (h : l+1 < r) :
    (go Q (t+1) l r).read ω = some (q,Z) ↔
      ∃ u B, (Q ((l+r)/2)).read ω = some (u,B) ∧
        match B with
        | none => q = u ∧ Z = none
        | some Y => ∃ v, q = u+v ∧
            (if Y.labels.card = m then go Q t l ((l+r)/2) else go Q t ((l+r)/2) r).read
              (skipBits u ω) = some (v,Z) := by
  rw [go,ite_eq_left h,Attempt.chain_iff]
  refine exists_congr fun u => exists_congr fun B => and_congr_right fun hB => ?_
  cases B with
  | none => rfl
  | some Y =>
    have he := entire (Y := Y) (hgood _ (by omega) _ _ _ hB)
    have hm (y : Option (Boundary G)) : y.map (fun a => a) = y := by cases y <;> rfl
    simp only [he,hm]
    constructor
    · rintro ⟨v,y,hq,hv,rfl⟩
      exact ⟨v,hq,hv⟩
    · rintro ⟨v,hq,hv⟩
      exact ⟨v,Z,hq,hv,rfl⟩

theorem fare_succ (t : ℕ) (hgood : Good Q) (hr : r ≤ m) (h : l+1 < r)
    {u : ℕ} {Y : G.Packed ((l+r)/2)} (hY : (Q ((l+r)/2)).read ω = some (u,some Y)) :
    fare Q bill (t+1) l r ω = bill ((l+r)/2) ω +
      (if Y.labels.card = m then fare Q bill t l ((l+r)/2) else fare Q bill t ((l+r)/2) r)
        (skipBits u ω) := by
  have he := entire (Y := Y) (hgood _ (by omega) _ _ _ hY)
  simp only [fare,ite_eq_left h,(Q _).suffix_read hY,he]

end GraphicMI.Ram.Fresh.Arbor
