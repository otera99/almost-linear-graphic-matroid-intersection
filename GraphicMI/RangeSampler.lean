module

public import GraphicMI.PrefixSampler
import Mathlib.Data.Nat.Log

/-!
# Sequential rejection sampling of a bounded integer

Each iteration consumes a full RAM word. Its low r bits give a candidate,
so both the transcript and the reported end position match the RAM loop.
Neither a table of decoded words nor a stream reindexing is used.
-/

@[expose] public section

namespace GraphicMI.RangeSampler

open WordRAM MeasureTheory
open scoped ENNReal

variable (w r n : ℕ)

/-- The j-th candidate from a stream beginning at the current bit position. -/
def candidate (ω : Bits) (j : ℕ) := readWord ω (j * w) r

def pending (i : ℕ) : Set Bits := {ω | ∀ j < i, n ≤ candidate w r ω j}

def hit (i : ℕ) (x : Fin n) : Set Bits :=
  pending w r n i ∩ {ω | candidate w r ω i = x.val}

variable {w r n} {ω ω' : Bits} {i j : ℕ} {x y : Fin n}

theorem pending_depends (hr : r ≤ w) (n i : ℕ) :
    DependsOn (· ∈ pending w r n i) {t | t < i * w} := by
  intro ω ω' heq
  have he (j : ℕ) (hj : j < i) : candidate w r ω j = candidate w r ω' j := by
    apply readWord_congr
    intro t _ ht
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at h
    exact heq t (by change t < i*w; omega)
  exact propext ⟨fun h j hj => (he j hj) ▸ h j hj, fun h j hj => (he j hj).symm ▸ h j hj⟩

theorem measurable_pending (hr : r ≤ w) (n i : ℕ) : MeasurableSet (pending w r n i) :=
  measurableSet_of_dependsOn_finite (Set.finite_lt_nat _) (pending_depends hr n i)

theorem measurable_hit (hr : r ≤ w) (i : ℕ) (x : Fin n) : MeasurableSet (hit w r n i x) :=
  (measurable_pending hr n i).inter
    ((measurableSet_singleton _).preimage (measurable_readWord (i*w) r))

theorem unique (hi : ω ∈ hit w r n i x) (hj : ω ∈ hit w r n j y) : i = j ∧ x = y := by
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact (x.isLt.not_ge (hi.2 ▸ hj.1 i h)).elim
  · exact ⟨rfl, Fin.ext (hi.2.symm.trans hj.2)⟩
  · exact (y.isLt.not_ge (hj.2 ▸ hi.1 j h)).elim

theorem hit_congr (hr : r ≤ w) (hi : ω ∈ hit w r n i x)
    (he : ∀ t < (i+1)*w, ω' t = ω t) : ω' ∈ hit w r n i x := by
  have hm := pending_depends hr n i (x := ω') (y := ω)
  rw [Nat.succ_mul] at he
  refine ⟨(iff_of_eq (hm (fun t ht => he t (Nat.lt_add_right _ ht)))).mpr hi.1, ?_⟩
  exact (readWord_congr (pos := i*w) (w := r)
    (fun t _ ht => he t (by omega))).trans hi.2

variable (w r n) in
open Classical in
/-- Partial result of the unbounded loop. A divergent read returns none. -/
noncomputable def read (ω : Bits) : Option (ℕ × Fin n) :=
  if h : ∃ i x, ω ∈ hit w r n i x then some ((h.choose + 1)*w, h.choose_spec.choose)
  else none

theorem read_iff {q : ℕ} : read w r n ω = some (q,x) ↔
    ∃ i, ω ∈ hit w r n i x ∧ (i+1)*w = q := by
  rw [read]
  split
  next h =>
    have hh := h.choose_spec.choose_spec
    constructor
    · intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨h.choose, hh, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hu := unique hh hj
      rw [hu.2, hu.1]
  next h =>
    exact iff_of_false (by simp) (fun ⟨j,hj,_⟩ => h ⟨j,x,hj⟩)

theorem determined (hr : r ≤ w) (n : ℕ) : PrefixDetermined (read w r n) := by
  intro ω ω' q x h he
  obtain ⟨i, hi, rfl⟩ := read_iff.mp h
  exact read_iff.mpr ⟨i, hit_congr hr hi he, rfl⟩

noncomputable def miss (r n : ℕ) : ℝ≥0∞ := 1 - (n : ℝ≥0∞) / 2^r

theorem pending_mass (hr : r ≤ w) (hn : n ≤ 2^r) (i : ℕ) :
    coins (pending w r n i) = miss r n ^ i := by
  induction i with
  | zero => simp [pending]
  | succ i ih =>
    let E := {ω | candidate w r ω i < n}
    have he : pending w r n (i+1) = pending w r n i ∩ Eᶜ := by
      ext ω
      simp only [pending, E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Nat.forall_lt_succ_right, not_lt]
    have hm : MeasurableSet E := measurableSet_lt (measurable_readWord (i*w) r) measurable_const
    have hd : DependsOn (· ∈ Eᶜ) {j | i*w ≤ j} := by
      intro ω ω' h
      have heq : candidate w r ω i = candidate w r ω' i := readWord_congr (fun j hj _ => h j hj)
      simp [E, heq]
    rw [he, coins_inter_eq_mul_lt_ge _ (pending_depends hr n i) hd, ih, pow_succ,
      measure_compl hm (measure_ne_top _ _), measure_univ]
    exact congrArg (_ * ·) (congrArg (1 - ·) (coins_readWord_lt (i*w) r n hn))

theorem hit_mass (hr : r ≤ w) (hn : n ≤ 2^r) (i : ℕ) (x : Fin n) :
    coins (hit w r n i x) = miss r n ^ i * ((2 : ℝ≥0∞)^r)⁻¹ := by
  have hd : DependsOn (· ∈ {ω | candidate w r ω i = x.val}) {j | i*w ≤ j} := by
    intro ω ω' h
    have heq : candidate w r ω i = candidate w r ω' i := readWord_congr (fun j hj _ => h j hj)
    simp [heq]
  rw [hit, coins_inter_eq_mul_lt_ge _ (pending_depends hr n i) hd, pending_mass hr hn]
  exact congrArg (_ * ·) (coins_readWord_eq (i*w) r x.val (x.isLt.trans_le hn))

theorem mass (hr : r ≤ w) (hn : n ≤ 2^r) (x : Fin n) :
    coins (PrefixSampler.event (read w r n) x) = (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ := by
  have he : PrefixSampler.event (read w r n) x = ⋃ i, hit w r n i x := by
    ext ω
    simp only [PrefixSampler.event, Set.mem_ofPred_eq, read_iff, Set.mem_iUnion]
    exact ⟨fun ⟨_, i, h, _⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨_,i,h,rfl⟩⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i => hit w r n i x)) :=
    fun _ _ ne => Set.disjoint_left.mpr fun _ hi hj => ne (unique hi hj).1
  have hle : (n : ℝ≥0∞) / 2^r ≤ 1 := by
    rw [← coins_readWord_lt 0 r n hn]
    exact prob_le_one
  have hzero : (2 : ℝ≥0∞)^r ≠ 0 := pow_ne_zero _ (by simp)
  have hfin : (2 : ℝ≥0∞)^r ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt))
  rw [he, measure_iUnion hd (fun i => measurable_hit hr i x),
    tsum_congr (fun i => hit_mass hr hn i x), ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric, miss, ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, div_eq_mul_inv,
    ENNReal.mul_inv (.inl hn') (.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_assoc,
    ENNReal.mul_inv_cancel hzero hfin, mul_one, Fintype.card_fin]

noncomputable def sampler (hr : r ≤ w) (hn : n ≤ 2^r) : PrefixSampler (Fin n) where
  read := read w r n
  determined := determined hr n
  mass := mass hr hn

theorem miss_half (hsmall : 2^r ≤ 2*n) : miss r n ≤ 2⁻¹ := by
  have hzero : (2 : ℝ≥0∞)^r ≠ 0 := pow_ne_zero _ (by simp)
  have hfin : (2 : ℝ≥0∞)^r ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have h : (2 : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞) / 2^r := by
    rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp), div_eq_mul_inv, ← mul_assoc]
    have hle : (2 : ℝ≥0∞)^r ≤ 2*n := by exact_mod_cast hsmall
    exact (ENNReal.mul_inv_cancel hzero hfin).symm.le.trans (mul_le_mul_left hle _)
  rw [miss, tsub_le_iff_right]
  exact ENNReal.inv_two_add_inv_two.symm.le.trans (add_le_add_right h _)

theorem clog_small (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2*n := by
  by_cases h : 1 < n
  · rw [show Nat.clog 2 n = (Nat.clog 2 n).pred + 1 from
      (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) h)).symm, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 h).le
  · simp [show n = 1 by omega]

/-- Number of machine words read, including the final successful draw. -/
noncomputable def draws (w r n : ℕ) (ω : Bits) : ℝ≥0∞ :=
  ∑' i, (pending w r n i).indicator (fun _ => 1) ω

theorem measurable_draws (hr : r ≤ w) (n : ℕ) : Measurable (draws w r n) :=
  Measurable.tsum fun _ => measurable_const.indicator (measurable_pending hr n _)

theorem draws_hit (hi : ω ∈ hit w r n i x) :
    draws w r n ω = ((i+1 : ℕ) : ℝ≥0∞) := by
  rw [draws, tsum_eq_sum (s := Finset.range (i+1))]
  · trans ∑ _j ∈ Finset.range (i+1), (1 : ℝ≥0∞)
    · refine Finset.sum_congr rfl fun j hj => Set.indicator_of_mem ?_ _
      exact fun k hk => hi.1 k (hk.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    · simp
  · intro j hj
    have hlt : i < j := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
    exact Set.indicator_of_notMem (fun h : ω ∈ pending w r n j => x.isLt.not_ge (hi.2 ▸ h i hlt)) _

theorem exists_hit (h : ω ∉ pending w r n i) :
    ∃ j < i, ∃ x : Fin n, ω ∈ hit w r n j x := by
  classical
  change ¬∀ j < i, n ≤ candidate w r ω j at h
  push Not at h
  have hj := Nat.find_spec h
  refine ⟨Nat.find h, hj.1, ⟨_,hj.2⟩, ?_, rfl⟩
  intro k hk
  exact Nat.le_of_not_lt fun hlt => Nat.find_min h hk ⟨hk.trans hj.1,hlt⟩

theorem tail (hr : r ≤ w) (hn : n ≤ 2^r) (hsmall : 2^r ≤ 2*n) (i : ℕ) :
    coins {ω | (i : ℝ≥0∞) < draws w r n ω} ≤ 2⁻¹ ^ i := by
  refine (measure_mono (t := pending w r n i) ?_).trans ?_
  · intro ω h
    by_contra hp
    obtain ⟨j,hj,x,hx⟩ := exists_hit hp
    change (i : ℝ≥0∞) < draws w r n ω at h
    apply (not_le_of_gt h)
    rw [draws_hit hx]
    exact_mod_cast Nat.succ_le_of_lt hj
  · rw [pending_mass hr hn]
    exact pow_le_pow_left₀ bot_le (miss_half hsmall) _

theorem expected (hr : r ≤ w) (hn : n ≤ 2^r) (hsmall : 2^r ≤ 2*n) :
    (∫⁻ ω, draws w r n ω ∂coins) ≤ 2 := by
  unfold draws
  rw [lintegral_tsum, ← ENNReal.tsum_geometric_two]
  · apply tsum_le_tsum
    intro i
    dsimp only
    rw [lintegral_indicator_const (measurable_pending hr n i), one_mul, pending_mass hr hn]
    exact pow_le_pow_left₀ bot_le (miss_half hsmall) _
  · exact fun i => (measurable_const.indicator (measurable_pending hr n i)).aemeasurable

end GraphicMI.RangeSampler
