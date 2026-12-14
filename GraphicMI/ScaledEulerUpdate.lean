module

public import GraphicMI.DecodeExchange
public import GraphicMI.ScaledSample
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# The indexed sampler of Lemma 24

One uniform index in `Fin (2 * d * K)` chooses the exchange class and
either a dyadic sample or the unchanged tree. Indexed input membership
avoids searching the candidate for every added return arc.
-/

@[expose] public section

namespace GraphicMI

variable {d K : ℕ}

theorem scaled_sample_size (hd : 0 < d) :
    d ≤ 2 ^ Nat.clog 2 d ∧ 2 ^ Nat.clog 2 d < 2 * d := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  by_cases h : 1 < d
  · have hc := Nat.clog_pos (by decide : 1 < 2) h
    conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self 2 h) (by decide)
  · simp [show d = 1 by omega]

namespace Gates

variable {V R E O D : Type*} {G : LGraph V E} {N : Gates E O D}
  [Fintype E] [Fintype D] [Fintype O] [DecidableEq E] [DecidableEq O] [DecidableEq D]
  {T F : Finset E} {M : ℕ} {f : Arc E O D → ℕ}

theorem takes_positive (hf : (N.network 1 M).Routes F f) {e : E} {o : O}
    (ht : N.Takes f e o) : 0 < f (.inl (.inl o)) := by
  obtain ⟨g, _, hp, rfl⟩ := ht
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => if N.toNode a = port (.inl (N.exit g)) then (f a : ℤ) else 0)
    (fun _ _ => by split <;> simp) (Finset.mem_univ (.inr (.inr (g,false))))
  rw [port_inflow hf, ite_eq_left (by rfl)] at h
  omega

end Gates
end GraphicMI

namespace GraphicMI.Gates.Layout

variable {V R E O D : Type*} {G : LGraph V E} {N : Gates E O D}
  [DecidableEq E] {H : N.Realization G} {T F : Finset E}
  {d K M n m q : ℕ} (L : Layout R H T K)
  (idx : E ≃ Fin q) (ev : Node E O D ≃ Fin n) (ea : Arc E O D ⊕ E ≃ Fin m)

/-- The first coordinate is a uniform draw from 2d possibilities. -/
def updateIndex (d K : ℕ) (hd : 0 < d) :
    Fin (2 * d * K) ≃ (Fin (2 ^ Nat.clog 2 d) ⊕ Fin (2 * d - 2 ^ Nat.clog 2 d)) × Fin K :=
  let h := Nat.add_sub_of_le (scaled_sample_size hd).2.le
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr ((finCongr h.symm).trans finSumFinEquiv.symm) (Equiv.refl _))

def unitUpdate (u : Vector Bool q) (active : E → Bool) (bound : ℕ)
    (f : Arc E O D → ℕ) (r : ℕ) (i : Fin (2 ^ r)) (j : Fin K) : Vector Bool q × ℕ :=
  let g := Sum.elim f (fun e => if active e then 1 else 0)
  let z := MaxFlow.Euler.Indexed.sample ev ea (N.network 1 0).closeTail
    (N.network 1 0).closeHead r g i
  let h := MaxFlow.Euler.Indexed.get ea z
  L.maskUpdate idx u (fun e => decide (h (.inr e) = 1)) bound (fun a => h (.inl a)) j

/-- Directly compute one scaled update. The returned count is the number
of gate probes for decoding after the Euler passes. -/
def scaledMaskUpdate (u : Vector Bool q) (active : E → Bool) (bound : ℕ)
    (f : Arc E O D → ℕ) (hd : 0 < d) (i : Fin (2 * d * K)) : Vector Bool q × ℕ :=
  let p := updateIndex d K hd i
  match p.1 with
  | .inl a => L.unitUpdate idx ev ea u active bound f (Nat.clog 2 d) a p.2
  | .inr _ => (u, 0)

variable [Fintype E] [Fintype D] [Fintype O] [DecidableEq O] [DecidableEq D]
  {idx : E ≃ Fin q} {u : Vector Bool q} {active : E → Bool}
  {bound : ℕ} {f : Arc E O D → ℕ}

include L in
private theorem row_output_le {p : ℕ} {Y : Fin p → Finset E} {h : Fin p → Arc E O D → ℕ}
    (hT : G.Forest T) (hf : (N.network d M).Routes F f) (hb : Fintype.card D ≤ bound)
    (hK : 0 < K) (hr : ∀ i, (N.network 1 M).Routes (Y i) (h i))
    (hsum : ∀ a, ∑ i, h i a = f a) (e : E) :
    (∑ i, edgeIndicator ((Y i).image fun x => (H.row bound (h i) x).1) e) ≤
      (d : ℤ) * edgeIndicator T e := by
  let Z i := (Y i).image fun x => (H.row bound (h i) x).1
  have positive (i) (he : e ∈ Z i) :
      e ∈ T ∧ ∃ o, H.edge o = e ∧ 0 < h i (.inl (.inl o)) := by
    obtain ⟨X, ho, _, ht⟩ := L.row_decode (hr i) hb hK
    unfold Z at he
    rw [← ho] at he
    refine ⟨(X.valid hT).outputs he, ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨o, hlabel, htake⟩ := ht x hx
    exact ⟨o, hlabel, takes_positive (hr i) htake⟩
  change ∑ i, edgeIndicator (Z i) e ≤ _
  by_cases hm : ∃ i, e ∈ Z i
  · obtain ⟨i, hi⟩ := hm
    obtain ⟨hmem, o, ho, _⟩ := positive i hi
    have hu : f (.inl (.inl o)) ≤ d := hf.1 (.inl (.inl o))
    calc
      _ ≤ ∑ j, (h j (.inl (.inl o)) : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold edgeIndicator
        split
        · obtain ⟨_, o', ho', hp⟩ := positive j ‹_›
          cases L.edge_inj (ho'.trans ho.symm)
          omega
        · simp
      _ ≤ _ := by
        rw [← Nat.cast_sum, hsum]
        simpa [edgeIndicator, hmem] using Int.ofNat_le.mpr hu
  · push Not at hm
    simp only [edgeIndicator, hm, ↓reduceIte, Finset.sum_const_zero]
    split <;> simp

/-- Conservation of the spanning forest invariant and (19), with its
denominator cleared, for the actual `scaledMaskUpdate` vector program. -/
theorem scaledMaskUpdate_spec (hu : ExchangeMask.support idx u = T)
    (ha : ∀ e, active e = true ↔ e ∈ F) (hT : G.SpanningForest T)
    (hf : (N.network d M).Routes F f) (hb : Fintype.card D ≤ bound)
    (hd : 0 < d) (hK : 0 < K) :
    let z := L.scaledMaskUpdate idx ev ea u active bound f hd
    (∀ j, G.SpanningForest (ExchangeMask.support idx (z j).1) ∧ (z j).2 ≤ Fintype.card D) ∧
    ∀ e, (2 * (d : ℤ) * K - d) * edgeIndicator T e + edgeIndicator F e ≤
      ∑ j, edgeIndicator (ExchangeMask.support idx (z j).1) e := by
  let r := Nat.clog 2 d
  let Y := fun i => ((N.network d M).sample ev ea F f r i).1
  let h := fun i => ((N.network d M).sample ev ea F f r i).2
  let a (i) (e) := decide (e ∈ Y i)
  obtain ⟨_, hr, hY, hs⟩ := unit_sample_spec ev ea hf (scaled_sample_size hd).1
  have hroute (i) : (N.network 1 M).Routes (Y i) (h i) := hr i
  have ha' (i) (e) : a i e = true ↔ e ∈ Y i := by simp [a]
  let unit := L.unitUpdate idx ev ea u active bound f r
  have eq (i) : unit i = L.maskUpdate idx u (a i) bound (h i) := by
    have hc : Sum.elim f (fun e => if active e then 1 else 0) = RoutingNetwork.close F f := by
      funext x
      cases x <;> simp [RoutingNetwork.close, ha]
    let g := MaxFlow.Euler.Indexed.get ea (MaxFlow.Euler.Indexed.sample ev ea
      (N.network d M).closeTail (N.network d M).closeHead r (RoutingNetwork.close F f) i)
    have hy : (fun e => decide (g (.inr e) = 1)) = a i := by
      funext e
      simp [a, Y, g, RoutingNetwork.sample]
    funext j
    unfold unit unitUpdate
    rw [hc, ← hy]
    rfl
  have hu' (i) := L.maskUpdate_correct hu (ha' i) hT (hroute i) hb hK
  let n' := 2 * d - 2 ^ r
  let Draw := (Fin (2 ^ r) ⊕ Fin n') × Fin K
  let next (s : Draw) := Sum.elim (fun i => unit i s.2) (fun _ => (u, 0)) s.1
  have hnext (s : Draw) : G.SpanningForest (ExchangeMask.support idx (next s).1) ∧
      (next s).2 ≤ Fintype.card D := by
    rcases s with ⟨i | i, j⟩
    · simp only [next, Sum.elim_inl, eq]
      exact (hu' i).1 j
    · exact ⟨hu.symm ▸ hT, Nat.zero_le _⟩
  let σ := updateIndex d K hd
  have hz (j) : L.scaledMaskUpdate idx ev ea u active bound f hd j = next (σ j) := by
    unfold scaledMaskUpdate next σ
    dsimp only
    cases (updateIndex d K hd j).1 <;> rfl
  refine ⟨fun j => ?_, fun e => ?_⟩
  · rw [hz]
    exact hnext _
  · have hinputs : ∑ i, edgeIndicator (Y i) e = edgeIndicator F e := by
      simpa [edgeIndicator, Nat.cast_sum, apply_ite, Y, r] using
        congrArg (Nat.cast : ℕ → ℤ) (hY e)
    have houtputs := L.row_output_le hT.1 hf hb hK hroute hs e
    have hunit (i) : ∑ j, edgeIndicator (ExchangeMask.support idx (unit i j).1) e =
        (K : ℤ) * edgeIndicator T e + edgeIndicator (Y i) e -
          edgeIndicator ((Y i).image fun x => (H.row bound (h i) x).1) e := by
      rw [eq]
      exact (hu' i).2 e
    simp only [hz]
    rw [σ.sum_comp (fun s => edgeIndicator (ExchangeMask.support idx (next s).1) e)]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [next, Sum.elim_inl, Sum.elim_inr, hu, hunit, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn : 2 * d = 2 ^ r + n' := (Nat.add_sub_of_le (scaled_sample_size hd).2.le).symm
    have hn' : 2 * (d : ℤ) = (↑(2 ^ r : ℕ) + (n' : ℤ)) := by exact_mod_cast hn
    rw [hn']
    linarith only [hinputs, houtputs]

end GraphicMI.Gates.Layout
