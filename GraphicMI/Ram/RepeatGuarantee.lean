module

public import GraphicMI.Ram.RepeatRuns
public import WordRAM.ProbRuns

/-!
# Las Vegas guarantee on actual Word-RAM runs

The running time is infinite on a nonterminating tape. Correctness
holds on every terminating tape, including any exceptional null set
from the adaptive sampler. A terminating computation only inspects a
finite prefix, and every cylinder of that form has positive measure.
-/

@[expose] public section

namespace GraphicMI.Ram.Repeat

open WordRAM Sampling MeasureTheory
open scoped ENNReal

variable {β : Type*} {xs ys : List ℕ} {encode : β → List ℕ} {len : Expr}
  {W N D stride T f n b k : ℕ} {p : Program} {trial : Stmt} {A : Attempt β}
  {c : Cost} {ω : Bits} {valid : β → Prop}

noncomputable def runtime (W : ℕ) (p : Program) (xs : List ℕ) (ω : Bits) : ℝ≥0∞ :=
  ⨅ t : ℕ, ⨅ _h : ∃ y, RunsTo W p xs ω y t, (t : ℝ≥0∞)

theorem unique {y z : List ℕ} {t u : ℕ}
    (a : RunsTo W p xs ω y t) (b : RunsTo W p xs ω z u) : y = z ∧ t = u := by
  obtain ⟨_,_,ha,rfl⟩ := runsTo_iff_exists_runs.mp a
  obtain ⟨_,_,hb,rfl⟩ := runsTo_iff_exists_runs.mp b
  obtain ⟨_,rfl,rfl⟩ := ha.det hb
  exact ⟨rfl,rfl⟩

theorem runtime_eq (h : RunsTo W p xs ω ys k) : runtime W p xs ω = k := by
  refine le_antisymm (iInf_le_of_le k (iInf_le_of_le ⟨ys,h⟩ le_rfl)) ?_
  exact le_iInf fun _ => le_iInf fun ⟨_,hr⟩ => Nat.cast_le.mpr (unique h hr).2.le

theorem runtime_top (h : ¬ ∃ y t, RunsTo W p xs ω y t) : runtime W p xs ω = ⊤ :=
  top_unique (le_iInf fun t => le_iInf fun ⟨y,hr⟩ => (h ⟨y,t,hr⟩).elim)

theorem measurable_runtime (W : ℕ) (p : Program) (xs : List ℕ) :
    Measurable (runtime W p xs) := by
  apply measurable_of_Iio
  intro t
  let st : State := {mem := initMem xs, regs := fun _ => 0, pos := 0}
  let s : Stmt := .call 0 0 [.const xs.length]
  convert measurableSet_exists_runs W p s st (fun _ _ k => (k:ℝ≥0∞) < t) using 1
  ext ω
  simp only [Set.mem_preimage,Set.mem_Iio,runtime,iInf_lt_iff,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k,⟨y,hr⟩,hk⟩
    obtain ⟨o,z,hz,_⟩ := runsTo_iff_exists_runs.mp hr
    exact ⟨o,z,k,hz,hk⟩
  · rintro ⟨o,z,k,hz,hk⟩
    exact ⟨k,⟨_,runsTo_iff_exists_runs.mpr ⟨o,z,hz,rfl⟩⟩,hk⟩

/-- Null sets cannot hide a finite run with an incorrect result. -/
theorem all_outputs {P : List ℕ → Prop}
    (h : ∀ᵐ σ ∂coins, ∃ y t, RunsTo W p xs σ y t ∧ P y)
    (hr : RunsTo W p xs ω ys k) : P ys := by
  obtain ⟨o,z,hz,hout⟩ := runsTo_iff_exists_runs.mp hr
  by_contra hbad
  let b : Fin z.pos → Bool := fun i => ω i
  have hzero : coins {σ | ∀ i : Fin z.pos, σ i.1 = b i} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro σ hσ
    rintro ⟨y,t,hrun,hgood⟩
    have h' : RunsTo W p xs σ ys k := runsTo_iff_exists_runs.mpr
      ⟨o,z,hz.congr_bits (fun i _ hi => hσ ⟨i,hi⟩),hout⟩
    exact hbad ((unique hrun h').1 ▸ hgood)
  rw [coins_prefix_cylinder] at hzero
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)) hzero

structure Guarantee (W : ℕ) (p : Program) (xs : List ℕ) (encode : β → List ℕ)
    (valid : β → Prop) (mean tail risk : ℝ≥0∞) : Prop where
  correct : ∀ {ω ys t}, RunsTo W p xs ω ys t → ∃ x, valid x ∧ encode x = ys
  halts : ∀ᵐ ω ∂coins, ∃ ys t, RunsTo W p xs ω ys t
  expected : (∫⁻ ω, runtime W p xs ω ∂coins) ≤ mean
  fast : coins {ω | tail < runtime W p xs ω} ≤ risk

theorem Guarantee.mono {a b c u v w : ℝ≥0∞}
    (h : Guarantee W p xs encode valid a b c) (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w) :
    Guarantee W p xs encode valid u v w :=
  ⟨h.correct,h.halts,h.expected.trans ha,
    (measure_mono fun _ hlt => hb.trans_lt hlt).trans (h.fast.trans hc)⟩

theorem guarantee (hp : Step xs encode len W N D stride T p trial A c)
    (h : Room xs W N D stride) (hcopy : p.HasAt f [copyWords])
    (he : p.procs[0]? = some (entry D f trial len))
    (ha : Estimate A valid c n (N^(b+1))) (hN : 2 ≤ N) :
    let t := ((T + overhead xs len : ℕ) : ℝ≥0∞)
    Guarantee W p xs encode valid (2*(t+50*n)+1)
      (t+(12*(cutoff n N b : ℝ≥0∞)+26)*n) ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  let t := ((T + overhead xs len : ℕ) : ℝ≥0∞)
  let total := A.block (block D) (charge N D) (due xs len T c)
  have run : ∀ᵐ ω ∂coins, ∃ x u, RunsTo W p xs ω (encode x) u ∧ valid x ∧
      (u:ℝ≥0∞) ≤ total ω := by
    filter_upwards [(ha.restart t).1] with ω hω
    obtain ⟨i,q,x,hj,hq,hx⟩ := hω
    obtain ⟨u,hu,hbound⟩ := runsTo hp h hcopy he hj hq
    exact ⟨x,u,hu,hx,hbound⟩
  have hb : runtime W p xs ≤ᵐ[coins] total := by
    filter_upwards [run] with ω hω
    obtain ⟨x,u,hr,_,hu⟩ := hω
    exact (runtime_eq hr).le.trans hu
  obtain ⟨hm,ht⟩ := ha.high_probability hN (le_refl (charge N D)) t
  refine ⟨fun {_ _ _} hr => all_outputs (P := fun ys => ∃ x, valid x ∧ encode x = ys) ?_ hr,
    ?_,(lintegral_mono_ae hb).trans hm,?_⟩
  · filter_upwards [run] with ω hω
    obtain ⟨x,u,hr,hx,_⟩ := hω
    exact ⟨_,u,hr,x,hx,rfl⟩
  · filter_upwards [run] with ω hω
    obtain ⟨x,u,hr,_⟩ := hω
    exact ⟨_,u,hr⟩
  · refine (measure_mono_ae ?_).trans ht
    filter_upwards [hb] with ω hω
    exact fun hlt => lt_of_lt_of_le hlt hω

end GraphicMI.Ram.Repeat
