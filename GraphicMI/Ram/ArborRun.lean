module

public import GraphicMI.Ram.ArborGuarantee
public import GraphicMI.Ram.ArborWidth
import Mathlib.Tactic.Linarith

/-! The search needs logarithmically many slots for its successive
queries, on top of the slots used inside each packing query. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM Fresh.Arbor Filter
open scoped ENNReal

variable {m n N b e : ℕ}

def Source (impl : Program → ℕ → List Stmt) :=
  ∀ {Q p : Program} {c D N b w m n : ℕ} {δ : ℝ},
    PackingBudget.Ready Q c D N (b+3) 1 0 w (δ/4) →
    Q.IsDeterministic → p.HasAt 4 (impl Q c) →
    ∀ (G : LGraph (Fin n) (Fin m)), G.Loopless → 2*m ≤ N → 8 ≤ N →
    (1+(ForestRound.exponent D+2)+1)*Ram.bits N ≤ w →
    ArborTrial.Available G p 4 w N (b+1) (ForestRound.exponent D+2) 0 (δ/4)

theorem slots (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, 1 + block R * ArborTrial.stride m ≤ (N+2)^1 := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow (1+12*(block R:ℝ)) 1 (δ := 1) one_pos] with N hl hp
  intro m hm
  rw [pow_one,Real.rpow_one] at hp
  rw [pow_one]
  have hc : Nat.clog 2 m ≤ Ram.bits N := (PackingBudget.depth m).trans
    (Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right hm 2)))
  have hh := ((Nat.cast_le (α := ℝ)).mpr hc).trans (bits_log N hl)
  have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (block R))
  change 1 ≤ Real.log ((N:ℝ)+2) at hl
  have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (block R))
  unfold ArborTrial.stride
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith

def Delivered (p : Program) (γ H N b : ℕ) (G : LGraph (Fin n) (Fin m)) (T : ℝ≥0∞) : Prop :=
  let xs := raw G N (b+3)
  let W := wordSize γ xs
  W ≤ H*Ram.bits N ∧
    Repeat.Guarantee W p xs (ArborTrial.output (G := G)) Boundary.Valid
      T T ((N^b:ℕ):ℝ≥0∞)⁻¹

def AtSize (p : Program) (γ H b e N : ℕ) (δ : ℝ) : Prop :=
  ∀ {m n : ℕ} (G : LGraph (Fin n) (Fin m)),
    2*m ≤ N → G.Loopless → Raw.Names G N e → Delivered p γ H N b G (Repeat.limit N δ)

theorem eventually {impl : Program → ℕ → List Stmt} (src : Source impl)
    (h : PackingBudget.Uniform) (b e : ℕ) :
    ∃ (p : Program) (γ H : ℕ), 1 ≤ γ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᶠ N : ℕ in atTop, AtSize p γ H b e N δ := by
  obtain ⟨Q,hQ,c,_,hs⟩ := h
  obtain ⟨D,hd⟩ := hs (b+3) 1
  let R := ForestRound.exponent D+2
  let γ := ForestRound.factor D (b+3) 1
  let H := Repeat.upper γ e
  let p := program R (impl Q c)
  have hγ : 4 ≤ γ := by unfold γ ForestRound.factor; omega
  have hR : 4 ≤ R := by unfold R ForestRound.exponent; omega
  have hc : 1+R+1 ≤ γ := by unfold R γ ForestRound.factor; omega
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨p,γ,H,by omega,fun δ hδ hδ' => ?_⟩
  filter_upwards [hd 0 H (Repeat.le_upper γ e) (δ/4) (by linarith),
    eventually_ge_atTop (b+8),slots R,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    polylog_le_rpow 100000000 3 (δ := δ/4) (by linarith),
    polylog_le_rpow (36*((b:ℝ)+5)+200) 1 (δ := δ/2) (by linarith),
    polylog_le_rpow 1000 0 (δ := δ/2) (by linarith)]
    with N hready hb hslots hl hwork hover hcost
  intro m n G hm hg hG
  have hm' : m ≤ N := by omega
  have hsize := size_mem (G := G) (N := N) (b := b+3)
  obtain ⟨hlo,hhi⟩ := Repeat.interval hsize (length_le hm')
    (values_le hG hm' (by omega)) γ
  obtain ⟨Rnd,bill,t,z,T,Z,_,hu,hz,ht,he,htrial⟩ :=
    src (hready _ hlo hhi) hQ (link R (impl Q c)) G hg hm (by omega)
      ((Nat.mul_le_mul_right _ hc).trans hlo)
  rw [pow_zero,one_mul] at hu
  rw [pow_zero,mul_one] at hcost
  have hx := work_bound hm' hδ hl hwork ht hz hu
  exact ⟨hhi,verified htrial (room hγ hm' hR (hslots m hm')) he (by omega)
    hcost hm' hx (allowance hm' (by omega) hδ hδ' hl hover hx)⟩

end GraphicMI.Ram.ArborEntry
