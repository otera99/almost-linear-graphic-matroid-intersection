module

public import GraphicMI.Ram.ArborBranch

/-!
# A well-founded binary search on the machine

The induction exponent bounds the current interval length. It is never
read by the machine. Thus no logarithm subroutine is needed for the search.
-/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

variable {m n w N b T R f ask scan emit : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    {a : Slots} {x : PackTrial.Addr} {σ : Bits} {Z : Option (Boundary G)}
    {t l r j q : ℕ} (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost)

theorem choose {d J : ℕ} {c : ℝ≥0∞}
    (hp : p.procs[f]? = some (searchBody ask scan emit f))
    (ha : Bounds m n w a) (hl : l ≤ r) (hr : r ≤ m)
    (hd : d + Arg.test.size + 1 ≤ duration m T t)
    (hJ : J ≤ j+2*(t+2))
    (hc : Body w p (if l+1 < r then nextBody ask scan f else endBody ask emit)
      (vs x a m N b (vertices G) l r) σ q (c + d) (startAt G x a w)
      (fits w N R x.base J) (ArborTrial.endAt G x a w Z)) :
    Call w p f (vs x a m N b (vertices G) l r) σ q
      (c + duration m T t) (startAt G x a w)
      (fits w N R x.base (j+2*(t+2))) (ArborTrial.endAt G x a w Z) := by
  apply Fresh.Driver.call hp
  intro st hf ω hword hreg ho hσ
  obtain ⟨z,i,y,hb,ht,hpos,⟨hlo,hhi,hy⟩,hpost⟩ := hc hword hreg ho hσ
  have he := eval_test ha hl hr hreg
  refine ⟨z,Arg.test.size+i+1,y,runs_cond_iff.mpr ⟨_,i,he,?_,rfl⟩,?_,hpos,
    ⟨hlo,hhi,hy.trans (frontier_le hJ)⟩,hpost⟩
  · by_cases h : l+1 < r <;> simpa [h] using hb
  · rw [← Nat.cast_succ] at ht ⊢
    exact pad ht (by omega)

def Terminal (G : LGraph (Fin n) (Fin m)) (p : Program) (ask emit w N b R : ℕ)
    (Q : ∀ k, Attempt (G.Packed k)) (bill : ℕ → Cost) (T : ℕ) :=
  ∀ {l r j q : ℕ} {x : PackTrial.Addr} {σ : Bits} {a : Slots} {Z : Option (Boundary G)},
    Bounds m n w a → j+4 ≤ (N+2)^1 → x.base ≤ frontier N R j → r ≤ m →
    (∀ B, Z = some B → Boundary.Valid B) →
    (Fresh.Arbor.finish Q r).read σ = some (q,Z) →
    Body w p (endBody ask emit) (vs x a m N b (vertices G) l r) σ q
      (ticket Q bill r σ + endTime m T) (startAt G x a w)
      (fits w N R x.base (j+4)) (ArborTrial.endAt G x a w Z)

theorem closed_case (hp : p.procs[f]? = some (searchBody ask scan emit f))
    (hterm : Terminal G p ask emit w N b R Q bill T)
    (ha : Bounds m n w a) (hZ : ∀ B, Z = some B → Boundary.Valid B)
    (hl : l ≤ r) (hr : r ≤ m) (hs : ¬l+1 < r)
    (hj : j+2*(t+2) ≤ (N+2)^1) (hx : x.base ≤ frontier N R j)
    (h : (Fresh.Arbor.finish Q r).read σ = some (q,Z)) :
    Call w p f (vs x a m N b (vertices G) l r) σ q
      (ticket Q bill r σ + duration m T t) (startAt G x a w)
      (fits w N R x.base (j+2*(t+2))) (ArborTrial.endAt G x a w Z) := by
  apply choose hp ha hl hr (base_bound t) (by omega : j+4 ≤ j+2*(t+2))
  rw [ite_eq_right hs]
  exact hterm ha (by omega) hx hr hZ h

theorem recursive (hp : p.procs[f]? = some (searchBody ask scan emit f))
    (hscan : p.procs[scan]? = some ColorPath.scan)
    (hq : ∀ k ≤ m, Query G p ask w N b R k (Q k) (bill k) T)
    (good : Good Q) (hterm : Terminal G p ask emit w N b R Q bill T)
    (ha : Bounds m n w a) (hZ : ∀ B, Z = some B → Boundary.Valid B) (t : ℕ) :
    Recursive G p f w N b R Q bill T a Z t := by
  induction t with
  | zero =>
    intro l r j q x σ hl hr hg hj hx h
    rw [pow_zero] at hg
    exact closed_case Q bill hp hterm ha hZ hl hr (by omega) hj hx h
  | succ t ih =>
    intro l r j q x σ hl hr hg hj hx h
    by_cases hs : l+1 < r
    · apply choose hp ha hl hr step_bound le_rfl
      rw [ite_eq_left hs]
      exact mid_body Q bill ih hq good hscan ha hs hr hg hj hx h
    · rw [go_stop Q hs] at h
      rw [fare_stop Q bill hs]
      exact closed_case Q bill hp hterm ha hZ hl hr hs hj hx h

theorem loop_meets (hp : p.procs[f]? = some (searchBody ask scan emit f))
    (hscan : p.procs[scan]? = some ColorPath.scan)
    (hq : ∀ k ≤ m, Query G p ask w N b R k (Q k) (bill k) T)
    (good : Good Q) (hterm : Terminal G p ask emit w N b R Q bill T)
    (hg : G.Loopless) :
    Loop G p f w N b R Q bill T := by
  intro j a x σ q Z ha hj hx h
  have hZ (B) (he : Z = some B) : Boundary.Valid B := by
    subst Z
    exact go_correct Q good (initial_window hg) h
  intro st args hf ω reg
  exact recursive Q bill hp hscan hq good hterm ha hZ _ (by omega : 0 ≤ m) le_rfl
    (initial_window hg).gap hj hx h reg

end GraphicMI.Ram.ArborTrial
