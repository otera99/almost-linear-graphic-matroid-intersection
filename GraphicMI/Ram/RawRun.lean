module

public import GraphicMI.Ram.RawBounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Complete ordinary trial from the six original columns to a checked
price split and a forest on the original labels. The same prefix sampler
applies at every permitted restart point. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM WordRAM.Sep TrialSetup TrialDraw Normalize Sampling FlowDriver
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

variable {Q Q' p : Program} {m n r A c D c' D' N b e ℓ W f : ℕ} {δ : ℝ}
    (h : Ready Q Q' c D c' D' N b e ℓ W δ)

include h

theorem Ready.budget {C : ℕ} (hm : m ≤ N) (hC : C ≤ m) (hA : A ≤ N^e) :
    let s := C+1+(ordinaryCount N b A+1)
    ∃ t : ℕ, Real.log ((N : ℝ)+2)^ℓ * ((t+50*s : ℕ) : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
      ∀ u : ℕ, Real.log ((N : ℝ)+2)^(ℓ+1) * (PriceLink.allowance C N b A u : ℝ) ≤
        (C+1 : ℝ) * ((N : ℝ)+2)^δ → time m C b W u ≤ t := by
  intro s
  have hl : 1 ≤ Real.log ((N : ℝ)+2)^ℓ := one_le_pow₀ (by linarith [h.trial.large])
  have ht := h.cost hm hC (h.trial.add (t := 0) hA (by simp; positivity))
  rw [← time_eq] at ht
  have he : Real.log ((N : ℝ)+2)^ℓ * ((50*s : ℕ) : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left _ _))
      ((by norm_num : (0:ℝ) ≤ 1).trans hl)) ht
  obtain ⟨t,ht,hmax⟩ := uniform_time hl he
  refine ⟨t,ht,fun u hu => hmax _ ?_⟩
  unfold s
  rw [time_eq]
  exact h.cost hm hC hu

theorem Ready.run_bounded (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)
    (hp : p.HasAt f (code Q Q' c c' f))
    (hQ : Q.IsDeterministic) (hQ' : Q'.IsDeterministic)
    (hb : 0 < b) (hm : m ≤ N) (hA : A ≤ N^e) (ha : ∀ i, (a i).natAbs ≤ A) :
    Bounded G H a p f W N b A (PriceLink.exponent D D' e) ℓ δ := by
  let I := live G H
  have hC : I.card ≤ m := live_le G H
  have hN := h.trial.allow.1
  have hr := (widths hN h.trial.setup).2.1
  have hc := (widths hN h.trial.setup).2.2
  have hlim := (TrialParams.fits hN hA (by omega : 1 ≤ N) (by omega : 1 ≤ N) h.trial.setup).rounds
  obtain ⟨X⟩ := source G I (left_loopless G H) hm
  obtain ⟨Y⟩ := source H I (right_loopless G H) hm
  obtain ⟨t,ht,hmax⟩ := h.budget hm hC hA
  obtain ⟨hp₀,hp₁,hp₃,hp₂⟩ := links hp
  let solve := PriceOrder.ordinary (a ∘ Restrict.index I) X Y (prog Q c) (scale D+4) b A
  let L := ordinarySampler (Equiv.refl (Fin I.card)) hr A hc
  let R := Attempt.fixed L (fun τ => (solve τ).map (restore G H a))
  let bill := arrays (Equiv.refl (Fin I.card)) hr hc (classBudget_pos _) (ordinaryCount N b A)
  refine ⟨R,bill,t,bounded_estimates G H a X Y (prog Q c) (scale D+4) hN hb ha hr hc,ht,?_⟩
  intro j x st hf args q ω result reg hj hx hw hi ho hread
  obtain ⟨⟨q',τ⟩,hq,he⟩ := Option.map_eq_some_iff.mp hread
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hstart,hfr,hvalid,hslots,hsmall,hd⟩ := h.place hm hC hA hj hx
  have hbound := h.limit hj ((Nat.sub_le (trialRounds N b A) 1).trans
    ((le_max_left _ _).trans (h.trial.horizon A hA)))
  have hw' := wordsOk_startState (evalArgs_lt hw.1 hw.2 hi) hw.2 (pos := st.pos)
  obtain ⟨X',Y',z,k₁,hprep⟩ := enter G H a x hp₁ hN hm hA h.trial.setup hsmall hstart hw' ho
  obtain ⟨_,u,hu,hcost⟩ := h.trial.sample X' Y' _ _ a (Restrict.index I)
    hp₂ hQ hQ' hb hA ha hj hvalid hslots hfr
  rw [stable _ X' X Y' Y] at hu
  obtain ⟨y,k,last,hy,hk,hpost⟩ := body_run G H a x X' Y' τ (solve τ) hr hc
    hp₀ hp₃ ha hsmall hd hlim hstart hbound hw hi hprep (hu τ) hq reg
  exact ⟨y,k,last,hy,hk.trans (add_le_add le_rfl
    (Nat.cast_le.mpr (Nat.add_le_add_right (hmax u hcost) _))),hpost⟩

theorem Ready.run (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)
    (hp : p.HasAt f (code Q Q' c c' f))
    (hQ : Q.IsDeterministic) (hQ' : Q'.IsDeterministic)
    (hb : 0 < b) (hm : m ≤ N) (hA : A ≤ N^e) (ha : ∀ i, (a i).natAbs ≤ A) :
    Available G H a p f W N b A (PriceLink.exponent D D' e) ℓ δ := by
  obtain ⟨R,bill,t,he,ht,hp⟩ := h.run_bounded G H a hp hQ hQ' hb hm hA ha
  exact ⟨R,bill,t,⟨fun ω q x hx => (he.correct ω q x hx).1,he.reject,he.positive,he.work⟩,ht,hp⟩

end GraphicMI.Ram.Raw
