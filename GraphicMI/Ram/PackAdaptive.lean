module

public import GraphicMI.Ram.PackStep
public import GraphicMI.Ram.PackOracleLaw
import Mathlib.Tactic.Linarith

/-! One comparison prefix, then as many independent integer trials as
necessary, with the full cost of each block reset. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM WordRAM.Std PackTrial Rank Sampling MeasureTheory
open scoped ENNReal

variable {m n k R N W b A : ℕ} {code : List Stmt} {G : LGraph (Fin n) (Fin m)}
    {a : Fin m → ℤ} {weight : Bool} {q : Queries} {δ : ℝ}

def complete (R : ℕ) (code : List Stmt) : Program :=
  prog (Repeat.entry R 22 call len) (wrapper code)

def exactOutput (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (k : ℕ) (ys : List ℕ) :=
  ∃ Z : G.Packed k, Z.Optimal a ∧ PackTrial.output Z = ys

theorem prepend {β : Type*} {i r : ℕ} {ω : Bits} {Z : β} {Rnd : Attempt β}
    (hj : ω ∈ Rnd.pending i)
    (hq : Rnd.read ((Rnd.rest^[i]) ω) = some (r,some Z))
    (R N C T : ℕ) (bill : Cost) :
    Rnd.block (block R) (Repeat.charge N R) (fun σ => (T:ℝ≥0∞) + bill σ) ω + C ≤
    Rnd.block (block R) (Repeat.charge N R) (fun σ => ((T+C:ℕ):ℝ≥0∞) + bill σ) ω := by
  have hs : (Rnd.rest^[i]) ω ∉ Rnd.failed := by
    rintro ⟨r',hr⟩
    rw [hq] at hr
    cases hr
  rw [Rnd.block_eq hj hs (show 0 < block R from Nat.succ_pos _),
      Rnd.block_eq hj hs (show 0 < block R from Nat.succ_pos _),
      add_right_comm,Finset.sum_range_succ,Finset.sum_range_succ,
      add_assoc _ _ (C:ℝ≥0∞),add_right_comm (T:ℝ≥0∞) _ C,Nat.cast_add]
  exact add_le_add_left (add_le_add_left
    (Finset.sum_le_sum fun _ _ => add_le_add_left le_self_add _) _) _

def deterministic (m k : ℕ) :=
  extra m k + (len.size + 17*(6+4*m)+100) + (time m+8)

theorem large {t n : ℕ} (hu : ((t+50*n : ℕ):ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^(δ/2))
    (hm : m ≤ N)
    (hd : (deterministic m k : ℝ) ≤ ((N:ℝ)+2)^(1+δ/2)) :
    ((t+extra m k + (len.size + 17*(6+4*m)+100) + (time m+8) : ℕ):ℝ≥0∞) ≤
      ENNReal.ofReal (4*((N:ℝ)+2)^(1+δ/2)) := by
  have hx : 0 < (N:ℝ)+2 := by positivity
  have hy : (m+1:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast (show m+1 ≤ N+2 by omega)
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hx.le _))
  rw [show ((N:ℝ)+2)*((N:ℝ)+2)^(δ/2) = ((N:ℝ)+2)^(1+δ/2) by rw [Real.rpow_add hx,Real.rpow_one]] at h₁
  have ht : (t:ℝ) ≤ ((N:ℝ)+2)^(1+δ/2) :=
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans h₁
  have hl : ((t+deterministic m k:ℕ):ℝ) ≤ 4*((N:ℝ)+2)^(1+δ/2) := by
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  simpa only [deterministic,←Nat.add_assoc,ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hl

set_option maxHeartbeats 800000 in
theorem adaptive
    (h : PackTrial.Available G a (PackTrial.program R code) 27 W N (b+1) A R k 0 (δ/2))
    (hq : Total q) (he : Perturb.Encodes a (scores q m) weight)
    (hN : 2 ≤ N) (hm : 0 < m) (hm' : m ≤ N) (hk : k ≤ m)
    (hR : 4 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ W)
    (ha : ∀ i, (a i).natAbs < 2^W)
    (hv : ∀ v ∈ input G weight N (b+2) A k, v < 2^W)
    (hroom : Repeat.Room (integer G a weight N (b+2) A k) W N R 2)
    (hd : (deterministic m k : ℝ) ≤ ((N:ℝ)+2)^(1+δ/2))
    (hall : ∀ n ≤ envelope N (scaledRounds N (b+2) A), Allowance N b n δ) :
    Guarantee q W (complete R code) (input G weight N (b+2) A k) (exactOutput G a k)
      (time m+2) (Repeat.limit N δ) ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  obtain ⟨Rnd,bill,t,n,hn,hest,hbound,htrial⟩ := h
  rw [pow_zero,one_mul] at hbound
  obtain ⟨hcopy,hbody,hguard,_⟩ := PackTrial.links R code
  have hxs := hroom.width
  rw [integer_length] at hxs
  have hstep : Repeat.Step (integer G a weight N (b+2) A k) PackTrial.output len W N R 2 (t+extra m k) (PackTrial.program R code) call Rnd bill := htrial.step hbody hguard hm' hk hR hw hxs weight
  let T := t+extra m k + Repeat.overhead (integer G a weight N (b+2) A k) len
  let T' := ((T+(time m+8) : ℕ):ℝ≥0∞)
  have hl : T' ≤ ENNReal.ofReal (4*((N:ℝ)+2)^(1+δ/2)) := by
    unfold T' T Repeat.overhead
    rw [integer_length]
    exact large hbound hm' hd
  obtain ⟨h₁,h₂⟩ := (hall n hn).ennreal
  obtain ⟨hmean,htail⟩ := hest.high_probability hN (le_refl (Repeat.charge N R)) T'
  refine guarantee (B := Rnd.block (block R) (Repeat.charge N R)
      (fun σ => T' + bill σ)) ?_ (hmean.trans (le_trans (by gcongr) h₁))
      ((measure_mono ?_).trans htail)
  · filter_upwards [(hest.restart T').1] with ω hω
    obtain ⟨i,r,Z,hj,hr,hZ⟩ := hω
    obtain ⟨z,u,hbody,hout,hcost⟩ := Repeat.body_runs hstep hroom hcopy hj hr
    obtain ⟨s,hs,hle⟩ := compose q G a weight hq he hm hxs ha hv hbody hout
    refine ⟨_,_,hs,⟨Z,hZ,rfl⟩,?_⟩
    refine (le_trans ?_ (prepend hj hr R N (time m+8) T bill))
    refine le_trans ?_ (add_le_add_left hcost _)
    rw [←Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  · intro σ hσ
    exact lt_of_le_of_lt (le_trans (by gcongr) h₂) hσ

end GraphicMI.Ram.PackCompare
