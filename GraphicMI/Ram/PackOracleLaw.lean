module

public import GraphicMI.Ram.PackDispatch
public import GraphicMI.Ram.RepeatBudget

/-! All finite outputs and their exact comparison logs, including on
null sets, are covered by the same correctness and query bounds. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM Rank MeasureTheory
open scoped ENNReal

variable {q : Queries} {W t n : ℕ} {p : Program} {ω : Bits}
    {xs ys : List ℕ} {valid : List ℕ → Prop} {T ε : ℝ≥0∞}

noncomputable def runtime (q : Queries) (W : ℕ) (p : Program) (xs : List ℕ) (ω : Bits) : ℝ≥0∞ :=
  ⨅ t : ℕ, ⨅ _h : ∃ y, RunsToO (oracle q) W p () xs ω y () t, (t : ℝ≥0∞)

theorem same {σ : Type} {O : Oracle σ} {d a b : σ} {zs : List ℕ} {u : ℕ}
    (h : RunsToO O W p d xs ω ys a t) (h' : RunsToO O W p d xs ω zs b u) :
    ys = zs ∧ a = b ∧ t = u := by
  obtain ⟨_,_,ha,_,rfl⟩ := runsToO_iff_exists_runsO.mp h
  obtain ⟨_,_,hb,_,rfl⟩ := runsToO_iff_exists_runsO.mp h'
  obtain ⟨_,rfl,rfl,rfl⟩ := ha.det hb
  exact ⟨rfl,rfl,rfl⟩

theorem runtime_eq (h : RunsToO (oracle q) W p () xs ω ys () t) :
    runtime q W p xs ω = t := by
  refine le_antisymm (iInf_le_of_le t (iInf_le_of_le ⟨ys,h⟩ le_rfl)) ?_
  exact le_iInf fun _ => le_iInf fun ⟨_,hr⟩ => Nat.cast_le.mpr (same h hr).2.2.le

theorem runtime_top (h : ¬ ∃ y t, RunsToO (oracle q) W p () xs ω y () t) :
    runtime q W p xs ω = ⊤ :=
  top_unique (le_iInf fun t => le_iInf fun ⟨y,hr⟩ => (h ⟨y,t,hr⟩).elim)

theorem measurable_runtime (q : Queries) (W : ℕ) (p : Program) (xs : List ℕ) :
    Measurable (runtime q W p xs) := by
  apply measurable_of_Iio
  intro t
  let st : State := {mem := initMem xs, regs := fun _ => 0, pos := 0}
  let s : Stmt := .call 0 0 [.const xs.length]
  convert measurableSet_exists_runsO (oracle q) W p s st () (fun _ _ _ k => (k:ℝ≥0∞) < t) using 1
  ext ω
  simp only [Set.mem_preimage,Set.mem_Iio,runtime,iInf_lt_iff,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k,⟨y,hr⟩,hk⟩
    obtain ⟨o,z,hz,_⟩ := runsToO_iff_exists_runsO.mp hr
    exact ⟨o,z,(),k,hz,hk⟩
  · rintro ⟨o,z,_,k,hz,hk⟩
    exact ⟨k,⟨_,runsToO_iff_exists_runsO.mpr ⟨o,z,hz,by simp [oracle],rfl⟩⟩,hk⟩

theorem all_logs
    (ha : ∀ᵐ σ ∂coins, ∃ y u, Executed q W p xs σ y u n ∧ valid y)
    (h : RunsToO (oracle q) W p () xs ω ys () t) :
    valid ys ∧ Executed q W p xs ω ys t n := by
  obtain ⟨L,hl,_⟩ := log_runsTo h
  suffices valid ys ∧ L.length ≤ n from ⟨this.1,h,L,hl,this.2⟩
  obtain ⟨o,z,hz,hall,hout⟩ := runsToO_iff_exists_runsO.mp hl
  by_contra hbad
  let bits : Fin z.pos → Bool := fun i => ω i
  have hzero : coins {σ | ∀ i : Fin z.pos, σ i.1 = bits i} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ha)
    intro σ hσ
    rintro ⟨y,u,⟨_,L',hr,hL⟩,hgood⟩
    have h' : RunsToO (oracle q).withLog W p ((),[]) xs σ ys ((),L) t :=
      runsToO_iff_exists_runsO.mpr ⟨o,z,hz.congr_bits (fun i _ hi => hσ ⟨i,hi⟩),hall,hout⟩
    obtain ⟨rfl,hlog,_⟩ := same hr h'
    cases hlog
    exact hbad ⟨hgood,hL⟩
  rw [coins_prefix_cylinder] at hzero
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)) hzero

structure Guarantee (q : Queries) (W : ℕ) (p : Program) (xs : List ℕ)
    (valid : List ℕ → Prop) (comparisons : ℕ) (T ε : ℝ≥0∞) : Prop where
  correct : ∀ {ω ys t}, RunsToO (oracle q) W p () xs ω ys () t →
    valid ys ∧ Executed q W p xs ω ys t comparisons
  halts : ∀ᵐ ω ∂coins, ∃ ys t, RunsToO (oracle q) W p () xs ω ys () t
  expected : (∫⁻ ω, runtime q W p xs ω ∂coins) ≤ T
  fast : coins {ω | T < runtime q W p xs ω} ≤ ε

theorem guarantee {B : Bits → ℝ≥0∞}
    (h : ∀ᵐ σ ∂coins, ∃ y u, Executed q W p xs σ y u n ∧ valid y ∧ (u:ℝ≥0∞) ≤ B σ)
    (hm : (∫⁻ σ, B σ ∂coins) ≤ T) (ht : coins {σ | T < B σ} ≤ ε) :
    Guarantee q W p xs valid n T ε := by
  have hr : runtime q W p xs ≤ᵐ[coins] B := by
    filter_upwards [h] with σ hσ
    obtain ⟨_,_,hu,_,hb⟩ := hσ
    exact (runtime_eq hu.1).le.trans hb
  refine ⟨fun {_ _ _} hy => all_logs ?_ hy,?_,(lintegral_mono_ae hr).trans hm,?_⟩
  · filter_upwards [h] with σ hσ
    obtain ⟨_,_,hu,hv,_⟩ := hσ
    exact ⟨_,_,hu,hv⟩
  · filter_upwards [h] with σ hσ
    obtain ⟨_,_,hu,_⟩ := hσ
    exact ⟨_,_,hu.1⟩
  · refine (measure_mono_ae ?_).trans ht
    filter_upwards [hr] with σ hσ
    exact fun hh => lt_of_lt_of_le hh hσ

theorem Guarantee.mono {u : ℕ} {v : List ℕ → Prop} {T' ε' : ℝ≥0∞}
    (h : Guarantee q W p xs valid n T ε) (hv : ∀ y, valid y → v y)
    (hn : n ≤ u) (ht : T ≤ T') (he : ε ≤ ε') :
    Guarantee q W p xs v u T' ε' := by
  refine ⟨?_,h.halts,h.expected.trans ht,(measure_mono fun _ hlt =>
    ht.trans_lt hlt).trans (h.fast.trans he)⟩
  intro ω ys t hr
  obtain ⟨hys,_,L,hlog,hL⟩ := h.correct hr
  exact ⟨hv _ hys,hr,L,hlog,hL.trans hn⟩

end GraphicMI.Ram.PackCompare
