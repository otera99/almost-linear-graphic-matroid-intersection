module

public import GraphicMI.Ram.ReductionStep
public import GraphicMI.Ram.CentroidTrajectory

/-! Costed entry points on the two dense gate tables, uniform in the
choice of addresses for all columns. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM LGraph CentroidRoots

set_option synthInstance.maxSize 8192

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} {c D j b d A k l rounds : ℕ} {δ : ℝ} {Q : Program}

def PairRun (Q : Program) (c D k l : ℕ) (L : Side G T N) (R : Side H U N)
    (a : Fin m → ℤ) (time : ℕ) :=
  let Z := L.pair R
  let P := Z.net k l a
  (∃ t, Receipt Z.order P Q c D N t ∧ time = 1001*t) ∧
    ∀ (p q : SideAddr) (z : ℕ × ℕ),
      Implements Q c D N 0 time fun w =>
        pairSpec w c (L.buffer p) (R.buffer q) (negCosts a z) k l N
          (values Z.order P Q c D N)

def SplitRun (Q : Program) (c D k l : ℕ) (s : ScaledState G G)
    (L : Side G s.1.val N) (R : Side G s.2.val N)
    (a : Fin m ⊕ Fin m → ℤ) (time : ℕ) :=
  let Z := L.split (s := s) R
  let P := Z.net k l a
  (∃ t, Receipt Z.order P Q c D N t ∧ time = 1001*t) ∧
    ∀ (p q : SideAddr) (z z' : ℕ × ℕ),
      Implements Q c D N 1 time fun w =>
        splitSpec w c (L.buffer p) (R.buffer q) (negCosts (a ∘ Sum.inl) z)
          (negCosts (a ∘ Sum.inr) z') k l N (values Z.order P Q c D N)

variable (h : Allowance Q c D N b d j δ) (hn : Fintype.card (Fin m) ≤ N)
    (hk : k ≤ N) (hl : l ≤ N) (hA : A ≤ N^d)
    (hr : rounds ≤ max (trialRounds N b A) (scaledRounds N b A))

include h hn hk hl hA hr

theorem pair_round (L : Side G T N) (R : Side H U N) (a : Fin m → ℤ)
    (ha : ∀ e, (a e).natAbs ≤ A) (ξ : Fin m → Fin (perturbRange N b)) :
    ∃ t, PairRun Q c D k l L R (perturb a N ξ) t ∧
      (rounds : ℝ) * (Real.log ((N : ℝ)+2)^j * t) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ := by
  let Z := L.pair R
  let P := Z.net k l (perturb a N ξ)
  have hf := pair_conforms Z.L Z.R Z.order h.1 hn hk hl hA a ha ξ
  obtain ⟨t,ht,hc⟩ := h.2.2 A hA rounds hr Z.order P _ hf
  refine ⟨1001*t,⟨⟨t,ht,rfl⟩,fun p q z => ?_⟩,by simpa only [Fintype.card_fin] using hc⟩
  exact Receipt.pair Z.order P ht (L.pair_exact R p q z k l (perturb a N ξ))

theorem split_round (s : ScaledState G G) (L : Side G s.1.val N) (R : Side G s.2.val N)
    (a : Fin m ⊕ Fin m → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)
    (ξ : Fin m ⊕ Fin m → Fin (perturbRange N b)) :
    ∃ t, SplitRun Q c D k l s L R (perturb a N ξ) t ∧
      (rounds : ℝ) * (Real.log ((N : ℝ)+2)^j * t) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ := by
  let Z := L.split (s := s) R
  let P := Z.net k l (perturb a N ξ)
  have hf := split_conforms Z.L.toScene Z.R.toScene Z.order h.1 hn hk hl hA a ha ξ
  obtain ⟨t,ht,hc⟩ := h.2.2 A hA rounds hr Z.order P _ hf
  refine ⟨1001*t,⟨⟨t,ht,rfl⟩,fun p q z z' => ?_⟩,by simpa only [Fintype.card_fin] using hc⟩
  exact Receipt.split Z.order P ht (L.split_exact (s := s) R p q z z' k l (perturb a N ξ))

end GraphicMI.Ram.Reduction
