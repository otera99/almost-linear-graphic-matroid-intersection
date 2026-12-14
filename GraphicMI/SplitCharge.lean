module

public import GraphicMI.SolverOracle
public import GraphicMI.ScaledLocalCalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum the solver times over an adaptive, sequential split trace. -/

@[expose] public section
namespace GraphicMI

open Filter Topology LGraph WordRAM

theorem charge_list {X : Type*} (qs : List X) (size : X → ℕ) (cost : X → ℝ) (L B : ℝ)
    (h : ∀ q ∈ qs, L * cost q ≤ size q * B) :
    L * (qs.map cost).sum ≤ ((qs.map size).sum : ℕ) * B := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add,add_mul]
    exact add_le_add (h q List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem depth_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ Nat.clog 2 N,
      (n : ℝ) + 1 ≤ Real.log ((N : ℝ) + 2) ^ 2 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 5)] with N hN hl
  intro n hn
  have h : n ≤ Nat.log 2 N + 1 := hn.trans (Nat.clog_le_of_le_pow
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le)
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  change 5 ≤ Real.log ((N : ℝ) + 2) at hl
  nlinarith [log_control hN]

theorem charge_total {N n s k : ℕ} {t δ : ℝ}
    (hL : 0 < Real.log ((N : ℝ) + 2))
    (hd : (n : ℝ) + 1 ≤ Real.log ((N : ℝ) + 2) ^ 2)
    (hs : s ≤ n * N + (k - 1)) (hk : k ≤ N)
    (ht : Real.log ((N : ℝ) + 2) ^ 2 * t ≤ s * ((N : ℝ) + 2) ^ δ) :
    t ≤ ((N : ℝ) + 2) ^ (1 + δ) := by
  let X := (N : ℝ) + 2
  have hx : 0 < X := by unfold X; positivity
  have h : (s : ℝ) ≤ ((n : ℝ) + 1) * N := by
    exact_mod_cast (show s ≤ (n+1) * N by rw [Nat.succ_mul]; omega)
  have h' : (s : ℝ) ≤ Real.log X ^ 2 * X :=
    h.trans (mul_le_mul hd (by unfold X; linarith) (Nat.cast_nonneg _) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
  refine ht.trans ((mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hx.le δ)).trans_eq ?_)
  rw [mul_assoc,Real.rpow_add hx, Real.rpow_one]

namespace ScaledSolver

universe v e
variable {V : Type v} {E : Type e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {N b A : ℕ} (F : ScaledSolver.{max v e}) (G : LGraph V E)
  (args : List Expr) (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)

abbrev Task (E : Type*) (N b A : ℕ) := Query E (RandomLayer E N b A) N

/-- The state and the perturbed profits for this particular request. -/
def Charged (D : ℕ) (q : Task E N b A) (t : Fin (scaledRounds N b A) → ℕ) : Prop :=
  let L := G.subgraph q.edges
  have h := q.lower
  let sched := L.splitSchedule (G.subgraph_loopless hg _) (request_size hn _)
    (by omega : 0 < q.k/2) (by omega : 0 < q.k-q.k/2)
  let τ := q.sample (LGraph.index q.edges q.lower q.upper)
  let p (i : ↥q.edges) := q.a i.val
  let w := perturb (Sum.elim p p) N τ.1
  let plan := sched.plan F w
  ∀ i, (sched.build w (plan.state τ.2 i.val)).Billed F args D (t i)

def ChargedTrace (D : ℕ) (δ : ℝ) (qs : List (Task E N b A)) : Prop :=
  ∃ t : Task E N b A → Fin (scaledRounds N b A) → ℕ,
    (qs.map fun q => ∑ i, (t q i : ℝ)).sum ≤ ((N : ℝ) + 2) ^ (1 + δ) ∧
      ∀ q ∈ qs, F.Charged G args hg hn D q (t q)

/-- This includes the weighted root and every unit-profit descendant,
on every tape, even if the verification fails. -/
theorem trace_calls (b d : ℕ) :
    ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d, 1 ≤ A →
      ∀ {V : Type v} {E : Type e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LGraph V E) (hg : G.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
        (hN : 0 < N) (S : Finset E) (k : ℕ), k ≤ N →
        ∀ (a : E → ℤ), (∀ e, (a e).natAbs ≤ A) →
        ∀ n ≤ Nat.clog 2 N, ∀ τ : Fin n → RandomLayer E N b A,
          F.ChargedTrace G args hg hn D δ ((F.oracle G hg hn hN b A).trace n S k a τ) := by
  obtain ⟨D,hD⟩ := split_local_calls.{v,e} F args b d
  refine ⟨D, ?_⟩
  intro δ hδ
  filter_upwards [hD 2 δ hδ, depth_eventually] with N hcall hd
  intro A hA hpos V E _ _ _ _ G hg hn hN S k hk a ha n hn' τ
  let Q := F.oracle G hg hn hN b A
  let qs := Q.trace n S k a τ
  have each (q : Task E N b A) (hq : q ∈ qs) :
      ∃ t : Fin (scaledRounds N b A) → ℕ,
        Real.log ((N : ℝ) + 2) ^ 2 * (∑ i, (t i : ℝ)) ≤ q.size * ((N : ℝ) + 2) ^ δ ∧
          F.Charged G args hg hn D q t := by
    have hlo := q.lower
    have hhi := q.upper
    have hp := Q.trace_profits (S := S) (k := k) hpos ha τ q hq
    obtain ⟨t,ht,hex⟩ := hcall A hA (G.subgraph q.edges) (G.subgraph_loopless hg _)
      (request_size hn _) (by omega : 0 < q.k/2) (by omega : 0 < q.k-q.k/2)
      (by omega) (by omega) (fun i => q.a i.val) (fun i => hp i.val)
      (q.sample (LGraph.index q.edges q.lower q.upper))
    refine ⟨t,?_,hex⟩
    simpa only [Query.size,Fintype.card_coe,Nat.cast_add,Nat.cast_one] using ht
  choose! t ht hex using each
  refine ⟨t,?_,hex⟩
  have hcard : S.card ≤ N := by
    have := Finset.card_le_univ S
    rw [Fintype.card_sum] at hn
    omega
  have hs := (Q.trace_size n S k a τ).trans
    (Nat.add_le_add (Nat.mul_le_mul_left n hcard) le_rfl)
  exact charge_total (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    (hd n hn') hs hk (charge_list qs Query.size (fun q => ∑ i, (t q i : ℝ)) _ _ ht)

end ScaledSolver
end GraphicMI
