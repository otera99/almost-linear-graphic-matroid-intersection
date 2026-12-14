module

public import GraphicMI.Ram.TrialSetupService

/-! # Ordinary, scaled pair and split trial preparation -/

@[expose] public section
namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep WordRAM.Std TrialDraw Sampling
open scoped ENNReal

variable {w n m N b d u K : ℕ} {p : Program}

theorem width (hw : TrialParams.width N b d ≤ w) : Perturb.width N b d ≤ w :=
  (Nat.mul_le_mul_right _ (show b+d+8 ≤ 2*b+d+20 by omega)).trans hw

theorem widths (hN : 2 ≤ N) (hw : TrialParams.width N b d ≤ w) :
    1 < 2^w ∧ Nat.clog 2 (perturbRange N b) ≤ w ∧ Nat.clog 2 (classBudget N) ≤ w := by
  have h := TrialParams.fits hN (Nat.zero_le _) (le_refl N) (le_refl N) hw
  exact ⟨(by decide : 1 < 16).trans h.small,range_fits (by rw [perturb_modulus]; exact h.range),
    range_fits (by rw [class_modulus]; have := h.classes; omega)⟩

variable (hp : p.HasAt u (block u)) (a : Fin n → ℤ) (id : Fin m → Fin n) (flip : Bool)
  (X Y : Finset (Fin m)) (v : Ptr) (A : ℕ)
  (hN : 2 ≤ N) (ha : ∀ j, (a j).natAbs ≤ N^d) (hw : TrialParams.width N b d ≤ w)
  (hv : v.Valid m w) (hr : Nat.clog 2 (perturbRange N b) ≤ w)

include hp hN ha hw hv

theorem ordinary_works (hc : Nat.clog 2 (classBudget N) ≤ w) :
    Works w p u v m N (perturbRange N b) flip (classBudget N) m (ordinaryCount N b A)
      (pairTime m) (ordinarySampler (Equiv.refl (Fin m)) hr A hc)
      (fun τ => values τ.1 ++ classes τ.2)
      (arrays (Equiv.refl (Fin m)) hr hc (classBudget_pos _) (ordinaryCount N b A))
      (pairInput a id X Y v) (fun τ => pairResult a id flip X Y v N τ.1) := by
  have h0 : p.procs[u]? = some (service (u+2) (u+3)) := hp 0 (by simp [block])
  have h2 : p.procs[u+2]? = some draw := hp 2 (by simp [block])
  have h3 : p.procs[u+3]? = some (pair (u+5) (u+6)) := hp 3 (by simp [block])
  have h5 : p.procs[u+5]? = some Perturb.prepare := hp 5 (by simp [block])
  have h6 : p.procs[u+6]? = some copy := hp 6 (by simp [block])
  refine service_works h0 h2 (widths hN hw).1
    (TrialDraw.ordinary (Equiv.refl _) hr A hc) (setup_keeps h5 h6 h3 (.inl rfl))
    (fun τ _ => ?_) (fun τ => pair_flat _ _ _ _ _ _ _)
  exact pair_meets a id flip X Y v h5 h6 hN ha (width hw) hv h3 τ.1 (classes τ.2)

theorem pair_works [NeZero K] (hn : Nat.clog 2 K ≤ w) :
    Works w p u v m N (perturbRange N b) flip K m (rounds N b A) (pairTime m)
      (scaledSampler (Equiv.refl (Fin m)) hr A hn)
      (fun τ => values τ.1 ++ values τ.2)
      (arrays (Equiv.refl (Fin m)) hr hn (NeZero.pos _) (rounds N b A))
      (pairInput a id X Y v) (fun τ => pairResult a id flip X Y v N τ.1) := by
  have h0 : p.procs[u]? = some (service (u+2) (u+3)) := hp 0 (by simp [block])
  have h2 : p.procs[u+2]? = some draw := hp 2 (by simp [block])
  have h3 : p.procs[u+3]? = some (pair (u+5) (u+6)) := hp 3 (by simp [block])
  have h5 : p.procs[u+5]? = some Perturb.prepare := hp 5 (by simp [block])
  have h6 : p.procs[u+6]? = some copy := hp 6 (by simp [block])
  refine service_works h0 h2 (widths hN hw).1
    (TrialDraw.scaled (Equiv.refl _) hr A hn) (setup_keeps h5 h6 h3 (.inl rfl))
    (fun τ _ => ?_) (fun τ => pair_flat _ _ _ _ _ _ _)
  exact pair_meets a id flip X Y v h5 h6 hN ha (width hw) hv h3 τ.1 (values τ.2)

theorem split_works [NeZero K] (hn : Nat.clog 2 K ≤ w) :
    Works w p (u+1) v m N (perturbRange N b) flip K (m+m) (rounds N b A) (splitTime m)
      (scaledSampler (splitOrder m) hr A hn)
      (fun τ => values (τ.1 ∘ splitOrder m) ++ values τ.2)
      (arrays (splitOrder m) hr hn (NeZero.pos _) (rounds N b A))
      (splitInput a id X v) (fun τ => splitResult a id flip X v N τ.1) := by
  have h1 : p.procs[u+1]? = some (service (u+2) (u+4)) := hp 1 (by simp [block])
  have h2 : p.procs[u+2]? = some draw := hp 2 (by simp [block])
  have h4 : p.procs[u+4]? = some (split (u+5) (u+6)) := hp 4 (by simp [block])
  have h5 : p.procs[u+5]? = some Perturb.prepare := hp 5 (by simp [block])
  have h6 : p.procs[u+6]? = some copy := hp 6 (by simp [block])
  refine service_works h1 h2 (widths hN hw).1
    (TrialDraw.scaled (splitOrder m) hr A hn) (setup_keeps h5 h6 h4 (.inr rfl))
    (fun τ hbase => ?_) (fun τ => split_flat _ _ _ _ _ _)
  exact split_meets a id flip X v h5 h6 hN ha (width hw) hv h4 τ.1 (values τ.2) (by omega)

end GraphicMI.Ram.TrialSetup
