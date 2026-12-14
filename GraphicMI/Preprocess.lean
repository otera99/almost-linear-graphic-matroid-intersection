module

public import GraphicMI.PreprocessBasic
public import GraphicMI.RoundAlgorithm

/-!
# Lifting solutions after removing loops

After a successful reduced attempt, map the labels back to the original
ground set. This operation preserves the outcome of each verification
and the exact tape at which a sequence of independent restarts finishes.
The inverse failure target thus still uses the original size bound.
-/

@[expose] public section

namespace GraphicMI

namespace Restart

open MeasureTheory

variable {Ω X Y : Type*} (attempt : Ω → Option X) (f : X → Y)

theorem run_map (τ : ℕ → Ω) (n : ℕ) :
    run (fun ω => (attempt ω).map f) τ n = (run attempt τ n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ih]
    cases run attempt τ n <;> rfl

theorem pending_map (n : ℕ) :
    pending (fun ω => (attempt ω).map f) n = pending attempt n := by
  ext τ
  simp only [pending, Set.mem_ofPred_eq, run_map, Option.map_eq_none_iff]

theorem total_map (cost : Ω → ENNReal) (τ : ℕ → Ω) :
    total (fun ω => (attempt ω).map f) cost τ = total attempt cost τ := by
  simp only [total, pending_map]

variable [Fintype Ω]

theorem rejections_map :
    (Finset.univ.filter (fun ω => (attempt ω).map f = none)) =
      (Finset.univ.filter (fun ω => attempt ω = none)) := by
  ext ω
  simp only [Finset.mem_filter, Option.map_eq_none_iff]

/-- Deterministic postprocessing leaves all rejection and restart bounds unchanged. -/
theorem Guarantee.map [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {attempt : Ω → Option X} {valid : X → Prop} {valid' : Y → Prop} {M : ℕ}
    (h : Guarantee attempt valid M) (f : X → Y) (hf : ∀ x, valid x → valid' (f x)) :
    Guarantee (fun ω => (attempt ω).map f) valid' M := by
  constructor
  · intro τ n y hy
    rw [run_map, Option.map_eq_some_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hf _ (h.correct τ n x hx)
  · intro n
    rw [failed_prefixes (fun ω => (attempt ω).map f), rejections_map, ← failed_prefixes]
    exact h.counts n
  · intro n
    rw [pending_map]
    exact h.probability n
  · apply h.almostSure.mono
    intro τ hτ
    obtain ⟨n, x, hx⟩ := hτ
    exact ⟨n, f x, by rw [run_map, hx]; rfl⟩
  · simpa only [total_map] using h.attempts
  · intro cost
    simpa only [total_map] using h.expectedCost cost
  · intro cost T
    simpa only [total_map] using h.costTail cost T

end Restart

namespace LGraph

variable {V W E Ω : Type*} (G : LGraph V E) (H : LGraph W E)

/-- The objective on the remaining labels, without changing the profits. -/
def liveProfit (a : E → ℤ) (e : G.Live H) := a e.val

theorem liveProfit_le {A : ℕ} {a : E → ℤ} (hA : ∀ e, a e ≤ (A : ℤ)) :
    ∀ e, G.liveProfit H a e ≤ (A : ℤ) := fun e => hA e.val

theorem live_sum (a : E → ℤ) (J : Finset (G.Live H)) :
    (∑ e ∈ J.map (G.embed H), a e) = ∑ e ∈ J, G.liveProfit H a e :=
  Finset.sum_map _ _ _

/-- Exact equivalence for the two optimization problems, including ties. -/
theorem commonOptimum_live (a : E → ℤ) (I : Finset (G.Live H)) :
    (G.restrict (G.embed H)).CommonOptimum (H.restrict (G.embed H)) (G.liveProfit H a) I ↔
      G.CommonOptimum H a (I.map (G.embed H)) := by
  constructor
  · rintro ⟨hG, hH, hopt⟩
    refine ⟨(G.forest_restrict _ _).mp hG, (H.forest_restrict _ _).mp hH, ?_⟩
    intro S hS
    obtain ⟨J, rfl⟩ := G.common_forest_lift H hS.1 hS.2
    rw [live_sum, live_sum]
    exact hopt J ⟨(G.forest_restrict _ _).mpr hS.1, (H.forest_restrict _ _).mpr hS.2⟩
  · rintro ⟨hG, hH, hopt⟩
    refine ⟨(G.forest_restrict _ _).mpr hG, (H.forest_restrict _ _).mpr hH, ?_⟩
    intro J hJ
    rw [← live_sum, ← live_sum]
    exact hopt _ ⟨(G.forest_restrict _ _).mp hJ.1, (H.forest_restrict _ _).mp hJ.2⟩

/-- Run the loopless instance, restoring original labels on success. -/
def restore (attempt : Ω → Option (Finset (G.Live H))) (ω : Ω) : Option (Finset E) :=
  (attempt ω).map (Finset.map (G.embed H))

variable {attempt : Ω → Option (Finset (G.Live H))} {a : E → ℤ}

theorem restore_exact (hex : ∀ ω I, attempt ω = some I →
    (G.restrict (G.embed H)).CommonOptimum (H.restrict (G.embed H)) (G.liveProfit H a) I)
    (ω : Ω) {J : Finset E} (h : G.restore H attempt ω = some J) :
    G.CommonOptimum H a J := by
  obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (G.commonOptimum_live H a I).mp (hex ω I hI)

theorem restore_rejections [Fintype Ω] {N b : ℕ}
    (h : (Finset.univ.filter (fun ω => attempt ω = none)).card * N ^ b ≤ Fintype.card Ω) :
    (Finset.univ.filter (fun ω => G.restore H attempt ω = none)).card * N ^ b ≤
      Fintype.card Ω := by
  unfold restore
  rw [Restart.rejections_map]
  exact h

theorem restore_guarantee [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Nonempty Ω] {N b : ℕ} (h : Restart.Guarantee attempt
      ((G.restrict (G.embed H)).CommonOptimum (H.restrict (G.embed H)) (G.liveProfit H a))
      (N ^ b)) :
    Restart.Guarantee (G.restore H attempt) (G.CommonOptimum H a) (N ^ b) :=
  h.map (Finset.map (G.embed H)) (fun I => (G.commonOptimum_live H a I).mp)

end LGraph

end GraphicMI
