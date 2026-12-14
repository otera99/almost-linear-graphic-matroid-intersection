module

public import GraphicMI.Ram.PackExecution
public import GraphicMI.Ram.RawAlgorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The public output records a color for every original edge. Uniform
padding is chosen once, before the positive slack in the running time. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM Rank Filter
open scoped ENNReal

variable {m n b e N M γ H k : ℕ} {p : Program} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {weight : Bool} {x : Fin m → ℝ}

def colors (k : ℕ) (ys : List ℕ) := if k = 1 then ys.drop 2 else ys

def labels (m k : ℕ) (ys : List ℕ) :=
  Finset.univ.filter fun i : Fin m => (colors k ys).getD i.val 0 ≠ 0

def row (m : ℕ) (ys : List ℕ) (j : Fin k) :=
  Finset.univ.filter fun i : Fin m => (colors k ys).getD i.val 0 = j.val+1

structure Answer (G : LGraph (Fin n) (Fin m)) (k : ℕ) (weight : Bool) (x : Fin m → ℝ)
    (ys : List ℕ) : Prop where
  length : (colors k ys).length = m
  range : ∀ i : Fin m, (colors k ys).getD i.val 0 ≤ k
  forest : ∀ j : Fin k, G.Forest (row m ys j)
  disjoint : Pairwise (fun i j : Fin k => Disjoint (row m ys i) (row m ys j))
  cover : ∀ e, e ∈ labels m k ys ↔ ∃ j : Fin k, e ∈ row m ys j
  optimal : ∃ Z : G.Packed k, answer G Z = ys ∧ Z.labels = labels m k ys ∧
    Z.blocks.assign = row m ys ∧ objective weight x Z

theorem decode {ys : List ℕ} (h : correct G (objective (k := k) weight x) ys) :
    Answer G k weight x ys := by
  obtain ⟨Z,hZ,rfl⟩ := h
  have hc : colors k (answer G Z) = ColorPublisher.colors Z.blocks := by
    unfold colors answer
    split <;> rfl
  have hl : labels m k (answer G Z) = Z.labels := by
    ext i
    rw [labels,hc,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,List.getD_eq_getElem _ _ (by simp : i.val <
      (ColorPublisher.colors Z.blocks).length),Ne,ColorPublisher.unused,not_not]
  have hr : row m (answer G Z) = Z.blocks.assign := by
    funext j
    ext i
    rw [row,hc,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,List.getD_eq_getElem _ _ (by simp : i.val <
      (ColorPublisher.colors Z.blocks).length),ColorPublisher.selected]
  refine ⟨by rw [hc]; simp,?_,?_,?_,?_,Z,rfl,hl.symm,hr.symm,hZ⟩
  · intro i
    rw [hc,List.getD_eq_getElem _ _ (by simp)]
    by_cases he : i ∈ Z.labels
    · obtain ⟨j,hj⟩ := (Z.blocks.covers i).mp he
      rw [(ColorPublisher.selected Z.blocks j i).mpr hj]
      exact j.isLt
    rw [(ColorPublisher.unused Z.blocks i).mpr he]
    exact Nat.zero_le _
  · rw [hr]; exact Z.blocks.independent
  · rw [hr]; exact Z.blocks.separate
  · rw [hl,hr]; exact Z.blocks.covers

theorem double_bits (m : ℕ) : Ram.bits (m+m) ≤ 2*Ram.bits m := by
  have hp : m+m+2 < 2^(Ram.bits m+1) := by
    rw [pow_succ]
    have h : m+2 < 2^Ram.bits m := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have h := Nat.log_lt_of_lt_pow (by omega : m+m+2 ≠ 0) hp
  have h1 : 1 ≤ Ram.bits m := Nat.succ_pos _
  exact (Nat.succ_le_of_lt h).trans (by omega)

theorem limit_le (hM : M ≤ N) (hδ : 0 < δ) :
    let B := max (m+m) M
    let slack := if N ≤ m+m then min δ 1 else (1 : ℝ)
    Repeat.limit B slack ≤ Raw.budget (4*((N+2)^2)) m δ := by
  have hx := Raw.limit_le (m := m+m) hM (lt_min hδ one_pos)
  refine le_trans hx ?_
  unfold Raw.budget
  apply ENNReal.ofReal_le_ofReal
  have h : (1:ℝ) ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu : ((m+m:ℕ):ℝ)+2 ≤ 2*((m:ℝ)+2) := by push_cast; linarith
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (((N+2)^2:ℕ):ℝ)*(2*((m:ℝ)+2))^(1+min δ 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu (by
        have := lt_min hδ one_pos; linarith)) (by positivity)
    _ ≤ (((N+2)^2:ℕ):ℝ)*((4:ℝ)*((m:ℝ)+2)^(1+δ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      have h4 : (2:ℝ)^(1+min δ 1) ≤ 4 := by
        refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (show 1+min δ 1 ≤ 2 by linarith [min_le_right δ 1])) ?_
        norm_num
      exact mul_le_mul_of_nonneg_left (mul_le_mul h4
        (Real.rpow_le_rpow_of_exponent_le h (by linarith [min_le_left δ 1]))
        (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

structure RunsOn (p : Program) (γ H M b k : ℕ) (G : LGraph (Fin n) (Fin m))
    (weight : Bool) (x : Fin m → ℝ) (T risk : ℝ≥0∞) : Prop where
  width : wordSize γ (words G weight (max (m+m) M) b k) ≤ H * Ram.bits m
  execution : let xs := words G weight (max (m+m) M) b k
    Guarantee (compare weight x) (wordSize γ xs) p xs (Answer G k weight x) (queries m) T risk

theorem Delivered.runsOn {T T' : ℝ≥0∞}
    (h : Delivered p γ H (max (m+m) M) b k G weight x T) (ht : T ≤ T') :
    RunsOn p γ (H*(Ram.bits M*2)) M b k G weight x T' ((m^b:ℕ):ℝ≥0∞)⁻¹ := by
  obtain ⟨hw,hr⟩ := h
  refine ⟨hw.trans ?_,hr.mono (fun _ => decode) le_rfl ht ?_⟩
  · rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Raw.bits_max (m+m) M).trans
      (Nat.mul_le_mul_left _ (double_bits m)))
  · exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) b))

def Statement : Prop :=
  ∀ b e : ℕ, ∃ (p : Program) (γ H M : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {m n k : ℕ} (G : LGraph (Fin n) (Fin m)) (weight : Bool) (x : Fin m → ℝ),
        1 ≤ k → k ≤ m → Raw.Names G m e →
        RunsOn p γ H M b k G weight x (Raw.budget C m δ) ((m^b:ℕ):ℝ≥0∞)⁻¹

theorem algorithm {impl : Program → ℕ → List Stmt} (src : Source impl)
    (h : PackingBudget.Uniform) : Statement := by
  intro b e
  obtain ⟨p,γ,H,hγ,hs⟩ := eventually src h b e
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hs 1 one_pos)
  let M' := max M 2
  refine ⟨p,γ,H*(Ram.bits M'*2),M',hγ,le_max_right _ _,fun δ hδ => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs (min δ 1) (lt_min hδ one_pos))
  let N' := max N M'
  refine ⟨4*(N'+2)^2,by exact Nat.succ_le_of_lt (by positivity),?_⟩
  intro m n k G weight x hk hu hG
  have hrun : AtSize p γ H b e (max (m+m) M') (if N' ≤ m+m then min δ 1 else 1) := by
    split
    next h => exact hN _ ((le_max_left N M').trans (h.trans (le_max_left _ _)))
    next => exact hM _ ((le_max_left M 2).trans (le_max_right _ _))
  have hm : m+m ≤ max (m+m) M' := le_max_left _ _
  exact (hrun G weight x hm hk hu (hG.mono (by omega))).runsOn
    (limit_le (m := m) (le_max_right N M') hδ)

end GraphicMI.Ram.PackCompare
