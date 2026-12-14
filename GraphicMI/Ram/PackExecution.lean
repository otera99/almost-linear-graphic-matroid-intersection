module

public import GraphicMI.Ram.PackCharges
public import GraphicMI.Ram.SinglePair
import Mathlib.Tactic.Linarith

/-! Linking contract for the integer packing solver, plus the reduction
to one fixed oracle program across both real objectives and all k. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM Rank Filter Sampling
open scoped ENNReal

variable {m n b e N γ k : ℕ} {p : Program}

def Source (impl : Program → ℕ → List Stmt) :=
  ∀ {Q p : Program} {c D N b w k m n : ℕ} {δ : ℝ},
    PackingBudget.Ready Q c D N (b+2) 1 0 w (δ/2) →
    Q.IsDeterministic → p.HasAt 27 (impl Q c) →
    ∀ (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ),
    m+m ≤ N → 2 ≤ k → k ≤ m → (∀ i, (a i).natAbs ≤ m+1) →
    PackTrial.Available G a p 27 w N (b+1) (m+1) (ForestRound.exponent D + 2) k 0 (δ/2)

noncomputable def compare (weight : Bool) (x : Fin m → ℝ) :=
  if weight then weights (Equiv.refl _) x else pairs (Equiv.refl _) x

noncomputable def score (weight : Bool) (x : Fin m → ℝ) :=
  if weight then weightScore x else costScore x

def objective (weight : Bool) (x : Fin m → ℝ) {G : LGraph (Fin n) (Fin m)}
    (Z : G.Packed k) : Prop :=
  if weight then LGraph.Packed.MaxWeight x Z else LGraph.Packed.MinCost x Z

theorem comparison (weight : Bool) (x : Fin m → ℝ) :
    Total (compare weight x) ∧
    Perturb.Encodes (score weight x) (scores (compare weight x) m) weight ∧
    (∀ i, (score weight x i).natAbs ≤ m+1) ∧
    (∀ i : Fin m, rank (compare weight x) m i = (score weight x i).toNat) := by
  have h (q : Queries) (i : Fin m) : (scores q m).getD i 0 = rank q m i := by
    simp [scores]
  cases weight
  · refine ⟨pairs_total _ _,⟨List.length_ofFn,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩
    · rw [h]
      change (rank (pairs (Equiv.refl _) x) m i : ℤ) = costScore x i
      rw [rank_pairs]
      have := costScore_bounds x i
      simp only [Equiv.refl_apply]
      omega
    · change (costScore x i).natAbs ≤ m+1
      have := costScore_bounds x i
      rw [Fintype.card_fin] at this
      omega
    · exact rank_pairs (Equiv.refl _) x i
  · refine ⟨weights_total _ _,⟨List.length_ofFn,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩
    · rw [h]; exact decode_weight (Equiv.refl _) x i
    · change (weightScore x i).natAbs ≤ m+1
      have := weightScore_bounds x i
      rw [Fintype.card_fin] at this
      omega
    · have h := rank_weight (Equiv.refl _) x i
      change (rank (compare true x) m i : ℤ) = max 0 (score true x i) at h
      omega

theorem optimal (weight : Bool) (x : Fin m → ℝ) {G : LGraph (Fin n) (Fin m)}
    {Z : G.Packed k} (h : Z.Optimal (score weight x)) : objective weight x Z := by
  cases weight
  · exact LGraph.Packed.min_cost x h
  · exact LGraph.Packed.max_weight x h

def words (G : LGraph (Fin n) (Fin m)) (weight : Bool) (N b k : ℕ) :=
  if k = 1 then Compact.input (keys G) else input G weight N (b+2) (m+1) k

def Delivered (p : Program) (γ H N b k : ℕ) (G : LGraph (Fin n) (Fin m))
    (weight : Bool) (x : Fin m → ℝ) (T : ℝ≥0∞) : Prop :=
  let xs := words G weight N b k
  let W := wordSize γ xs
  W ≤ H * Ram.bits N ∧
    Guarantee (compare weight x) W p xs (correct G (objective (k := k) weight x))
      (queries m) T ((N^b:ℕ):ℝ≥0∞)⁻¹

def AtSize (p : Program) (γ H b e N : ℕ) (δ : ℝ) : Prop :=
  ∀ {m n k : ℕ} (G : LGraph (Fin n) (Fin m)) (weight : Bool) (x : Fin m → ℝ),
    m+m ≤ N → 1 ≤ k → k ≤ m → Raw.Names G N e →
    Delivered p γ H N b k G weight x (Repeat.limit N δ)

theorem eventually {impl : Program → ℕ → List Stmt} (src : Source impl)
    (h : PackingBudget.Uniform) (b e : ℕ) :
    ∃ (p : Program) (γ H : ℕ), 1 ≤ γ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, AtSize p γ H b e N δ := by
  obtain ⟨Q,hQ,c,_,hs⟩ := h
  obtain ⟨D,hd⟩ := hs (b+2) 1
  let R := ForestRound.exponent D + 2
  let γ := ForestRound.factor D (b+2) 1
  let H := Repeat.upper γ e
  let p := complete R (impl Q c)
  have hγ : 4 ≤ γ := by unfold γ ForestRound.factor; omega
  have hR : 4 ≤ R := by unfold R ForestRound.exponent; omega
  have hc : 1 + R + 1 ≤ γ := by unfold R γ ForestRound.factor; omega
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨p,γ,H,by omega,fun δ hδ => ?_⟩
  filter_upwards [hd 0 H (Repeat.le_upper γ e) (δ/2) (by linarith),
    eventually_ge_atTop (b+2),eventually_ge_atTop (1+block R*2),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow 30000 1 (δ := δ/2) (by linarith),scaled_overhead b (b+2) 1 hδ]
    with N hready hb hslots hl hpoly hall
  intro m n k G weight x hm hk hu hG
  have hm' : m ≤ N := by omega
  have hA : m+1 ≤ N := by omega
  have htime := queries_le hm' hl hpoly
  obtain ⟨hq,he,ha,hrank⟩ := comparison weight x
  by_cases h1 : k = 1
  · subst k
    simp only [Delivered,words,ite_true]
    refine ⟨single_width hG hm' γ,(direct G hq _ hrank (by omega : 2 ≤ γ)
      R (impl Q c) ((N^b:ℕ):ℝ≥0∞)⁻¹).mono ?_ le_rfl ?_ le_rfl⟩
    · rintro _ ⟨Z,hZ,hout⟩
      exact ⟨Z,optimal weight x hZ,hout⟩
    · have hq : (queries m:ℝ) ≤ ((N:ℝ)+2)^(1+δ) := htime.trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
          (by linarith))
      simpa only [Repeat.limit,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hq
  have hsize := size_mem (G := G) (weight := weight) (N := N) (b := b+2) (A := m+1) (k := k)
  obtain ⟨hlo,hhi⟩ := Repeat.interval hsize (length_le hm') (values_le hG hm' hu hb hA) γ
  have hv := hready _ hlo hhi
  have hp := (PackTrial.links R (impl Q c)).2.2.2
  have hcall := src hv hQ hp G _ hm (by omega : 2 ≤ k) hu ha
  obtain ⟨hbound,hroom⟩ := integer_room (G := G) (weight := weight) (b := b+2) (k := k)
    (A := m+1) hγ hm' hR (fun i => (ha i).trans hA) (by rw [pow_one]; omega)
  have hwidth := (Nat.mul_le_mul_right _ hc).trans hlo
  obtain ⟨hcmp,hdet⟩ := query_time hu
  have ht := adaptive hcall hq he (by omega) (by omega) hm' hu hR hwidth hbound
    (fun _ h => lt_two_pow_wordSize_of_mem (by omega : 1 ≤ γ) h)
    hroom ((Nat.cast_le.mpr hdet).trans htime) (hall _ (by simpa using hA))
  simp only [Delivered,words,ite_eq_right h1]
  refine ⟨hhi,ht.mono ?_ hcmp le_rfl le_rfl⟩
  rintro _ ⟨Z,hZ,hout⟩
  exact ⟨Z,optimal weight x hZ,by rwa [answer,ite_eq_right h1]⟩

end GraphicMI.Ram.PackCompare
