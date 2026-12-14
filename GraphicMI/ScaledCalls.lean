module

public import GraphicMI.ScaledBatch
public import GraphicMI.ScaledTurn
public import GraphicMI.RoundSolver
import Mathlib.Tactic.Positivity

/-!
# Word-RAM solver calls in a scaled trial

The returned integral flow determines both the candidate and the next
state distribution. Each charged invocation is on the actual state of the
trial. The costs of constructing its input and of postprocessing its output
are outside this call bound.
-/

@[expose] public section

namespace GraphicMI

open Filter Topology MinCostFlow WordRAM

universe u v w e x

structure ScaledSolver where
  program : Program
  c : ℕ
  K : ℝ
  ε : ℕ → ℝ
  deterministic : program.IsDeterministic
  tends : Tendsto ε atTop (𝓝 0)
  solve : ∀ {U A : Type u} [Fintype U] [Fintype A] [DecidableEq U] (net : CostNetwork U A),
    {f : A → ℕ // net.Minimizes f ∧
      net.Computes (Fintype.equivFin _) (Fintype.equivFin _) program c K ε f}

theorem ScaledSolver.of_circulation (h : CirculationStatement) : Nonempty ScaledSolver.{u} := by
  obtain ⟨p,c,K,ε,hd,ht,solve⟩ := CostNetwork.solver_of_circulation.{u,u} h
  refine ⟨⟨p,c,K,ε,hd,ht,?_⟩⟩
  intro U A _ _ _ net
  let pick := (solve net (Fintype.equivFin _) (Fintype.equivFin _)).fixed hd
  exact ⟨pick.choose, pick.choose_spec⟩

variable {V : Type v} {W : Type w} {E : Type e} {X : Type x} [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {k l N b A d : ℕ} {P : ScaledModel E X k l}

structure ScaledCall (P : ScaledModel E X k l) (a : X → ℤ) (N : ℕ) (s : ScaledState G H) where
  Node : Type u
  Arc : Type u
  [nodes : Fintype Node]
  [arcs : Fintype Arc]
  [dec : DecidableEq Node]
  net : CostNetwork Node Arc
  turn : ∀ f, net.Minimizes f → ScaledTurn P a N s

attribute [instance] ScaledCall.nodes ScaledCall.arcs ScaledCall.dec

structure ScaledSchedule (P : ScaledModel E X k l) (G : LGraph V E) (H : LGraph W E) (N : ℕ) where
  hk : 0 < k
  hl : 0 < l
  states : ∀ s : ScaledState G H, P.state₁ s.1.val ∧ P.state₂ s.2.val
  build : ∀ (a : X → ℤ) (s : ScaledState G H), ScaledCall.{u,v,w,e,x} P a N s

namespace ScaledCall

variable {a : X → ℤ} {s : ScaledState G H} (C : ScaledCall.{u,v,w,e,x} P a N s)

noncomputable def input := C.net.toInstance (Fintype.equivFin _) (Fintype.equivFin _)

noncomputable def step (F : ScaledSolver.{u}) :=
  C.turn (F.solve C.net).val (F.solve C.net).property.1

/-- This is the same flow as in step, encoded in the arc numbering of input. -/
def Executes (F : ScaledSolver.{u}) (D t : ℕ) : Prop :=
  wordSize F.c C.input.encode ≤ D * (Nat.log 2 (N + 2) + 1) ∧
  ∀ ω, RunsTo (wordSize F.c C.input.encode) F.program C.input.encode ω
    (C.net.output (Fintype.equivFin _) (Fintype.equivFin _) (F.solve C.net).val) t

end ScaledCall

namespace ScaledSchedule

variable (Q : ScaledSchedule.{u,v,w,e,x} P G H N) (F : ScaledSolver.{u}) [Fintype E]

noncomputable def plan (a : X → ℤ) :
    ScaledPlan P (ScaledState G H) a (scaledStep N) (scaledAlphabet k l N) :=
  ScaledTurn.plan Q.hk Q.hl Q.states (fun s => (Q.build a s).step F)

def TrialCalls (D j : ℕ) (δ : ℝ) (a : X → ℤ) (τ : ScaledInput X (scaledAlphabet k l N) N b A) :
    Prop :=
  let w := perturb a N τ.1
  let L := Q.plan F w
  ∃ t : Fin (scaledRounds N b A) → ℕ,
    Real.log ((N : ℝ) + 2) ^ j * (∑ i, (t i : ℝ)) ≤ ((N : ℝ) + 2) ^ (1 + δ) ∧
    ∀ i, (Q.build w (L.state τ.2 i.val)).Executes F D (t i)

omit [Fintype E] in
def Small (a : X → ℤ) (b d : ℕ) (B : ℝ) : Prop :=
  ∀ ξ : X → Fin (perturbRange N b), ∀ s, Fits N B (b + d + 8 + 1)
    (Q.build (perturb a N ξ) s).input

end ScaledSchedule

namespace ScaledSolver

variable (F : ScaledSolver.{u})

theorem calls (B : ℝ) (hB : 1 ≤ B) (b d : ℕ) :
    ∃ D : ℕ, ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ≤ N ^ d,
      ∀ {V : Type v} {W : Type w} {E : Type e} {X : Type x} [DecidableEq E] [Fintype E]
        {k l : ℕ} {P : ScaledModel E X k l} {G : LGraph V E} {H : LGraph W E}
        (Q : ScaledSchedule.{u,v,w,e,x} P G H N) (a : X → ℤ), Q.Small a b d B →
        ∀ τ : ScaledInput X (scaledAlphabet k l N) N b A, Q.TrialCalls F D j δ a τ := by
  obtain ⟨D, bound⟩ := scaled_calls_eventually F.c F.K F.ε F.tends B hB b d
  refine ⟨D, ?_⟩
  intro j δ hδ
  filter_upwards [bound j δ hδ, eventually_ge_atTop 1] with N htime hn
  intro A hA V W E X _ _ k l P G H Q a hf τ
  let w := perturb a N τ.1
  let L := Q.plan F w
  let C (i : Fin (scaledRounds N b A)) := Q.build w (L.state τ.2 i.val)
  have each (i : Fin (scaledRounds N b A)) : ∃ t : ℕ,
      (scaledRounds N b A : ℝ) * (Real.log ((N : ℝ) + 2) ^ j * t) ≤
        ((N : ℝ) + 2) ^ (1 + δ) ∧ (C i).Executes F D t := by
    obtain ⟨t, ht, hrun⟩ := (F.solve (C i).net).property.2
    obtain ⟨hword, htotal⟩ := htime A hA (C i).input
      ((C i).net.toInstance_valid _ _) (hf τ.1 _) t ht
    exact ⟨t, htotal, hword, hrun⟩
  choose t ht hrun using each
  refine ⟨t, ?_, hrun⟩
  rw [Finset.mul_sum]
  let R := scaledRounds N b A
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (roundBudget_pos hn
    (Nat.mul_pos (by decide) (classBudget_pos _)) (profitBudget_pos _ _ _) _)
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans_eq ?_
  simp [R, nsmul_eq_mul]

end ScaledSolver
end GraphicMI
