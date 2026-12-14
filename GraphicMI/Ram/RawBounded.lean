module

public import GraphicMI.Ram.RawStable

/-! Both signed prices are bounded by the input bound even on deleted
loops. Their three output columns therefore identify the certificate. -/

@[expose] public section

namespace GraphicMI.Ram.Raw

open WordRAM TrialDraw Normalize Sampling

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {m n r N b A W : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {a : Fin m → ℤ}

def Valid (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (A : ℕ) (C : Certified (Fin m)) :=
  Certified.Valid G H a C ∧ (∀ i, (C.left i).natAbs ≤ A) ∧ (∀ i, (C.right i).natAbs ≤ A)

theorem prices_eq {x y : Fin m → ℤ} (hx : ∀ i, (x i).natAbs ≤ A)
    (hy : ∀ i, (y i).natAbs ≤ A)
    (he : SplitCheck.codes (Equiv.refl _) A x = SplitCheck.codes (Equiv.refl _) A y) :
    x = y := by
  funext i
  have h := congrFun he i
  simp only [SplitCheck.codes,Equiv.refl_apply] at h
  have := hx i
  have := hy i
  omega

theorem Valid.injective {C D : Certified (Fin m)} (h : Valid G H a A C) (h' : Valid G H a A D)
    (he : PriceLink.buffer A (some C) = PriceLink.buffer A (some D)) : C = D := by
  dsimp only [PriceLink.buffer,SplitCheck.payload,SplitCheck.certificate] at he
  obtain ⟨hl,hr,hb⟩ := SplitCheck.fields_inj _ _ _ he
  have hl' := prices_eq h.2.1 h'.2.1 hl
  have hr' := prices_eq h.2.2 h'.2.2 hr
  have hf : C.forest = D.forest := by
    ext i
    have hi := congrFun hb i
    simp [SplitCheck.indicator] at hi
    grind
  cases C
  cases D
  congr 1

theorem bounded {X : CentroidRoots.Source G N} {Y : CentroidRoots.Source H N} {p : Program}
    {cw : ℕ} {τ : AlgorithmTape (Fin m) N b A} {C : Certified (Fin m)}
    (ha : ∀ i, (a i).natAbs ≤ A) (h : PriceOrder.ordinary a X Y p cw b A τ = some C)
    (i : Fin m) : (C.left i).natAbs ≤ A ∧ (C.right i).natAbs ≤ A := by
  obtain ⟨F,_,rfl⟩ := Option.map_eq_some_iff.mp h
  dsimp only [PriceSplit.second,PriceSplit.first]
  have := ha i
  omega

variable (G H a)

theorem bounded_estimates (X : Src G (live G H) N) (Y : Src H (live G H) N)
    (p : Program) (cw : ℕ) (hN : 2 ≤ N) (hb : 0 < b) (ha : ∀ i, (a i).natAbs ≤ A)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W) :
    let I := live G H
    let L := ordinarySampler (Equiv.refl (Fin I.card)) hr A hc
    let bill := arrays (Equiv.refl (Fin I.card)) hr hc (classBudget_pos _) (ordinaryCount N b A)
    let solve := PriceOrder.ordinary (a ∘ Restrict.index I) X Y p cw b A
    Estimate (Attempt.fixed L (fun τ => (solve τ).map (restore G H a))) (Valid G H a A)
      bill (I.card+1+(ordinaryCount N b A+1)) (N^b) := by
  intro I L bill solve
  have hM := hN.trans (Nat.le_pow hb)
  have hi (i) : ((a ∘ Restrict.index I) i).natAbs ≤ A := ha _
  have hg := PriceOrder.guarantee (a ∘ Restrict.index I) hi X Y p cw hN hb
  refine (TrialDraw.ordinary (Equiv.refl (Fin I.card)) hr A hc).estimate
    (hg.attach hM (fun _ => restore G H a) ?_) hM
  intro τ C he h
  have hc := bounded hi he
  have hb := restore_bound G H a C ha (fun i => (hc i).1) (fun i => (hc i).2)
  exact ⟨restore_valid G H a h,fun i => (hb i).1,fun i => (hb i).2⟩

def Bounded (p : Program) (f W N b A d ℓ : ℕ) (δ : ℝ) :=
  let C := (live G H).card
  let s := C+1+(ordinaryCount N b A+1)
  ∃ (R : Attempt (Certified (Fin m))) (bill : Sampling.Cost) (t : ℕ),
    Estimate R (Valid G H a A) bill s (N^b) ∧
    Real.log ((N : ℝ)+2)^ℓ * ((t+50*s : ℕ) : ℝ) ≤ (m+1 : ℝ)*((N : ℝ)+2)^δ ∧
    Trial G H a p f W N b A d R bill t

end GraphicMI.Ram.Raw
