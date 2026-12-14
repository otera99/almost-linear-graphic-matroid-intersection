module

public import GraphicMI.Ram.ArborSearch

/-! Correctness, risk and sampling charge for a whole binary search.
At most two packing calls are made after the interval has closed.
A failed call anywhere rejects the entire attempt. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Arbor
open WordRAM Sampling MeasureTheory
open scoped ENNReal
open Classical

variable {m n t l r q z M N b : ℕ} {G : LGraph (Fin n) (Fin m)}
    (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost)
    {ω : Bits} {Z : Boundary G}

theorem finish_correct (hgood : Good Q) (hw : Window G l r t) (h : r ≤ l+1)
    (hs : (finish Q r).read ω = some (q,some Z)) : Z.Valid := by
  obtain ⟨u,(_|Y),hu,hv⟩ := (finish_iff Q).mp hs
  · cases hv.2
  obtain ⟨v,(_|B),_,he,hz⟩ := hv
  · cases hz
  obtain rfl := Option.some.inj hz
  have hl := hgood _ ((Nat.sub_le _ _).trans hw.bounded) _ _ _ hu
  have hr := hgood _ hw.bounded _ _ _ he
  have hu : B.labels = Finset.univ := Finset.eq_univ_of_card _ (by
    simpa using ((entire (Y := B) hr).mp hw.high))
  have hn (hm : 0 < m) : ¬ G.Packing (r-1) Finset.univ := by
    have := hw.order hm
    rw [show r-1=l by omega]
    exact hw.low hm
  refine ⟨hw.bounded,hl,hu,?_,?_⟩
  · intro hm
    exact lt_of_le_of_ne (Y.labels.card_le_univ.trans_eq (by simp))
      (mt (entire (Y := Y) hl).mpr (hn hm))
  · intro j hj
    change r ≤ j
    have := hw.bounded
    by_contra! hlt
    exact hn (by omega) (hj.mono_budget (by omega))

theorem go_correct (hgood : Good Q) (hw : Window G l r t)
    (hs : (go Q t l r).read ω = some (q,some Z)) : Z.Valid := by
  induction t generalizing l r ω q with
  | zero =>
    have := hw.gap
    rw [pow_zero] at this
    exact finish_correct Q hgood hw (by omega) hs
  | succ t ih =>
    by_cases h : l+1 < r
    · obtain ⟨u,(_|Y),hu,hv⟩ := (go_iff Q hgood hw.bounded h).mp hs
      · cases hv.2
      obtain ⟨v,_,he⟩ := hv
      have hr := hw.bounded
      have hw' := hw.step h (B := Y) (hgood _ (by omega) _ _ _ hu)
      by_cases hc : Y.labels.card = m
      · rw [ite_eq_left hc] at hw' he
        exact ih hw' he
      · rw [ite_eq_right hc] at hw' he
        exact ih hw' he
    · rw [go_stop Q h] at hs
      exact finish_correct Q hgood hw (by omega) hs

private structure Counts {α : Type*} (A : Attempt α) (c : Cost) (z M d : ℕ) : Prop where
  reject : coins A.failed ≤ (d:ℝ≥0∞)*(M:ℝ≥0∞)⁻¹
  work : Sampling.Budget c (d*z)

private theorem Counts.mono {α : Type*} {A : Attempt α} {c : Cost} {d e : ℕ}
    (h : Counts A c z M d) (hle : d ≤ e) : Counts A c z M e :=
  ⟨h.reject.trans (mul_le_mul_left (Nat.cast_le.mpr hle) _),
    h.work.mono (Nat.mul_le_mul_right _ hle)⟩

private theorem Counts.chain {α β γ : Type*} {A : Attempt α} {B : Attempt β}
    {c e : Cost} {d j : ℕ} (ha : Counts A c z M d) (hb : Counts B e z M j) (f : α → β → γ) :
    Counts (A.chain B f) (fun ω => c ω + e (A.suffix ω)) z M (d+j) := by
  constructor
  · rw [Nat.cast_add,add_mul]
    exact (A.chain_reject B f).trans (add_le_add ha.reject hb.reject)
  · rw [Nat.add_mul]
    exact ha.work.add (A.suffix_budget hb.work)

variable (hq : ∀ k ≤ m, Estimate (Q k) (fun Y => G.MaximumPacking k Y.labels) (bill k) z M)
include hq

theorem good : Good Q := fun k hk => (hq k hk).correct

private theorem one_count (k : ℕ) (hk : k ≤ m) : Counts (Q k) (bill k) z M 1 := by
  constructor
  · simpa using (hq k hk).reject
  · simpa using (hq k hk).work

private theorem finish_count (hr : r ≤ m) :
    Counts (finish Q r) (ticket Q bill r) z M (t+2) := by
  have h := (one_count Q bill hq (r-1) (by omega)).chain (one_count Q bill hq r hr)
    (fun x y => (⟨r,x,y⟩ : Boundary G))
  exact h.mono (by omega)

private theorem go_count (hr : r ≤ m) :
    Counts (go Q t l r) (fare Q bill t l r) z M (t+2) := by
  induction t generalizing l r with
  | zero => exact finish_count Q bill hq hr
  | succ t ih =>
    by_cases h : l+1 < r
    · rw [go,fare,ite_eq_left h,ite_eq_left h]
      have hc := one_count Q bill hq ((l+r)/2) (by omega)
      by_cases he : G.Packing ((l+r)/2) Finset.univ
      · rw [ite_eq_left he,ite_eq_left he]
        exact (hc.chain (ih (l := l) (r := (l+r)/2) (by omega)) (fun _ y => y)).mono (by omega)
      · rw [ite_eq_right he,ite_eq_right he]
        exact (hc.chain (ih (l := (l+r)/2) hr) (fun _ y => y)).mono (by omega)
    · rw [go_stop Q h,fare_stop Q bill h]
      exact finish_count Q bill hq hr

omit hq in
theorem estimate_go (hg : G.Loopless)
    (hq : ∀ k ≤ m, Estimate (Q k) (fun Y => G.MaximumPacking k Y.labels) (bill k) z (N^(b+1)))
    (hb : 0 < b) (hN : 2 ≤ N) (hm : Nat.clog 2 m+2 ≤ N) :
    Estimate (go Q (Nat.clog 2 m) 0 m) Boundary.Valid (fare Q bill (Nat.clog 2 m) 0 m)
      ((Nat.clog 2 m+2)*z) (N^b) := by
  have hc := go_count (l := 0) (t := Nat.clog 2 m) Q bill hq le_rfl
  refine ⟨fun _ _ _ h => go_correct Q (good Q bill hq) (initial_window hg) h,
    hc.reject.trans ?_, hN.trans (Nat.le_pow hb),hc.work⟩
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine (mul_le_mul_left (Nat.cast_le.mpr hm) _).trans_eq ?_
  rw [pow_succ,Nat.cast_mul,ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)),
    mul_left_comm,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),mul_one]

end GraphicMI.Ram.Fresh.Arbor
