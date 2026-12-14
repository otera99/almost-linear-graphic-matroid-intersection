module

public import GraphicMI.ScaledImplementation
public import GraphicMI.PackingTrial
public import GraphicMI.SplitTrace

/-! The split recursion driven by the circulation program's own optimizers. -/

@[expose] public section
namespace GraphicMI.ScaledSolver

open LGraph
universe v e

variable {V : Type v} {E : Type e} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E] {N b A k : ℕ} (F : ScaledSolver.{max v e}) (G : LGraph V E)
  (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)

noncomputable def request (S : Finset E) (hk : 2 ≤ k) (a : E → ℤ)
    (τ : RequestTape S k N b A) : G.SplitAnswer S k a := by
  have h := F.split_correct (G.subgraph S) (G.subgraph_loopless hg S) (request_size hn S)
    (by omega : 0 < k/2) (by omega : 0 < k-k/2) (fun i => a i.val) τ
  exact G.liftSplit S a _ h.1 h.2

theorem request_failures (S : Finset E) (hk : 2 ≤ k) (hN : 0 < N)
    (a : E → ℤ) (ha : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    Risk (N ^ b) 1 (fun τ : RequestTape S k N b A => ¬ (F.request G hg hn S hk a τ).Legal) := by
  classical
  let f := Function.Embedding.subtype (· ∈ S)
  let D := G.subgraph S
  have hl : 0 < k/2 := by omega
  have hr : 0 < k-k/2 := by omega
  let _ : NeZero (scaledAlphabet (k/2) (k-k/2) N) := ⟨(scaledAlphabet_pos hl hr N).ne'⟩
  let sched := D.splitSchedule (G.subgraph_loopless hg S) (request_size hn S) hl hr
  let p := Sum.elim (a ∘ f) (a ∘ f)
  have h : Risk (N ^ b) 1 (fun τ : RequestTape S k N b A =>
      ScaledPlan.attempt (sched.plan F) p b A τ = none) := by
    apply Risk.iff_count.mpr
    rw [one_mul]
    exact ScaledPlan.rejections (sched.plan F) p (request_size hn S) hN
      (by rintro (i|i) <;> exact ha i.val) b
  apply h.mono
  intro τ hbad
  unfold ScaledPlan.attempt
  split
  next hg' =>
    have hj : ScaledSplit.Legal D (k/2) (k-k/2) (ScaledPlan.run (sched.plan F) p b A τ) := hg'
    exact (hbad ⟨Packing.map (f := f) hj.2.1, Packing.map (f := f) hj.2.2⟩).elim
  next => rfl

noncomputable def oracle (hN : 0 < N) (b A : ℕ) :
    G.SplitOracle (RandomLayer E N b A) N (N ^ b) A where
  call S _ hl hk a ω := F.request G hg hn S hl a (ω (index S hl hk))
  failures S k hl hk a ha := by
    let T (j : RequestIndex E N) := RequestTape j.1 j.2.val.val N b A
    exact Risk.project (Equiv.piSplitAt (index S hl hk) T)
      (F.request_failures G hg hn S hl hN a ha b)

noncomputable def packTrial (hl : 2 ≤ k) (hk : k ≤ N) (a : E → ℤ) (b A : ℕ) :
    PackingTape E k N b A → Option (G.Packed k) :=
  (F.oracle G hg hn (by omega) (b+1) A).attempt hl hk a

theorem pack_guarantee (hl : 2 ≤ k) (hk : k ≤ N) (hb : 0 < b)
    (hA : 1 ≤ A) {a : E → ℤ} (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (F.packTrial G hg hn hl hk a b A) (Packed.Optimal a) (N ^ b) :=
  (F.oracle G hg hn (by omega) (b+1) A).guarantee hl hk (by omega) hb hk rfl hA ha

end GraphicMI.ScaledSolver
