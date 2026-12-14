module

public import GraphicMI.CentroidTable
public import GraphicMI.Ram.TableSolver
public import GraphicMI.RoundSolver
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find

/-!
# Selecting the actual flow returned by the deterministic table solver

Fixing the program, word-size coefficient and input ordering determines
the same mathematical dispatch for every time exponent. Outside the
range of the eventual solver promise we use a total extension by finite
minimization. On all promised inputs the flow is returned by the program
on every machine tape, in the very ordering used by the caller.
-/

@[expose] public section

namespace GraphicMI.Ram

open WordRAM MinCostFlow Filter

universe u v

namespace CodeOrder

variable {V : Type u} {A : Type v} (o : CodeOrder V A) (L : CostNetwork V A)
  (p : Program) (c N : ℕ)

def instanceOf := L.toInstance o.nodes o.arcs

def words := wordSize c (FlowDriver.input N (o.instanceOf L))

def Runs (f : A → ℕ) (t : ℕ) :=
  ∀ ω, RunsTo (o.words L c N) p (FlowDriver.input N (o.instanceOf L)) ω
    (FlowDriver.result N (o.instanceOf L) (L.arcValues o.nodes o.arcs f)) t

theorem instance_zero : L.instanceD (fun _ => 0) o.nodes o.arcs = o.instanceOf L := by
  simp [CostNetwork.instanceD, instanceOf, CostNetwork.toInstance, List.ofFn_const]

variable [Fintype A] [DecidableEq V]

structure Receipt (L : CostNetwork V A) where
  flow : A → ℕ
  optimal : L.Minimizes flow
  time : ℕ

def Good (t : ℕ) := ∃ f, L.Minimizes f ∧ o.Runs L p c N f t

noncomputable def dispatch : Receipt L := by
  classical
  exact if h : ∃ t, o.Good L p c N t then
    let r := Nat.find_spec h
    ⟨r.choose,r.choose_spec.1,Nat.find h⟩
  else ⟨L.minimizer_exists.choose,L.minimizer_exists.choose_spec,0⟩

theorem dispatched {t : ℕ} (ht : o.Good L p c N t) :
    let r := o.dispatch L p c N
    o.Runs L p c N r.flow r.time ∧ r.time ≤ t := by
  classical
  have h : ∃ t, o.Good L p c N t := ⟨t,ht⟩
  unfold dispatch
  rw [dite_eq_left h]
  exact ⟨(Nat.find_spec h).choose_spec.2, Nat.find_min' h ht⟩

def Executed (H : ℕ) :=
  let r := o.dispatch L p c N
  o.words L c N ≤ H * bits N ∧ o.Runs L p c N r.flow r.time

def Charged (H j : ℕ) (δ : ℝ) :=
  o.Executed L p c N H ∧
    Real.log ((N : ℝ)+2)^j * (o.dispatch L p c N).time ≤
      (localSize (o.instanceOf L) : ℝ) * ((N : ℝ)+2)^δ

end CodeOrder

def Uniform (p : Program) (c H N j : ℕ) (δ B : ℝ) (d : ℕ) : Prop :=
  ∀ {V : Type u} {A : Type v} [Fintype A] [DecidableEq V]
    (o : CodeOrder V A) (L : CostNetwork V A),
    Fits N B d (o.instanceOf L) → o.Charged L p c N H j δ

theorem TableSolver.uniform (h : TableSolver.{u,v}) :
    ∃ p : Program, p.IsDeterministic ∧ ∀ (B : ℝ) (d : ℕ), ∃ c H : ℕ,
      ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Uniform.{u,v} p c H N j δ B d := by
  obtain ⟨p,hp,h⟩ := h
  refine ⟨p,hp,fun B d => ?_⟩
  obtain ⟨c,H,h⟩ := h B d
  refine ⟨c,H,fun j δ hδ => ?_⟩
  filter_upwards [h j δ hδ] with N hN
  intro V A _ _ o L fit
  have hrun := hN L (fun _ => 0) o.nodes o.arcs
  rw [o.instance_zero L] at hrun
  obtain ⟨hw,f,hf,hout⟩ := hrun fit ⟨_,L.zero_circulation⟩
  obtain ⟨t,ht,hcost⟩ := hout (fun _ => false)
  have hg : o.Good L p c N t := ⟨f,hf,runsTo_of_deterministic hp ht⟩
  obtain ⟨he,hle⟩ := o.dispatched L p c N hg
  have hlog := Real.log_nonneg (show 1 ≤ (N : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) N])
  exact ⟨⟨hw,he⟩,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle)
    (pow_nonneg hlog j)).trans hcost⟩

end GraphicMI.Ram
