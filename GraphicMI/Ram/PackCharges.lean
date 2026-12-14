module

public import GraphicMI.Ram.PackSingle
public import GraphicMI.Ram.PackingBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Word and time budgets for producing the integer instance,
publishing the result and running the direct branch. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM WordRAM.Std Rank

variable {m n γ R N b A k e : ℕ} {G : LGraph (Fin n) (Fin m)}
    {a : Fin m → ℤ} {weight : Bool} {δ : ℝ}

theorem query_time (hk : k ≤ m) :
    time m+2 ≤ queries m ∧ deterministic m k ≤ queries m := by
  have hd := Nat.mul_le_mul_left m (PackingBudget.depth m)
  have h1 : 1 ≤ Ram.bits m := Nat.succ_pos _
  have hl : PackTrial.len.size = 2 := rfl
  unfold deterministic PackTrial.extra time queries msortCost
  rw [hl]
  constructor <;> nlinarith

theorem queries_le (hm : m ≤ N) (hl : 1 ≤ Real.log ((N:ℝ)+2))
    (ht : 30000*Real.log ((N:ℝ)+2)^1 ≤ ((N:ℝ)+2)^δ) :
    (queries m : ℝ) ≤ ((N:ℝ)+2)^(1+δ) := by
  have hm' : (m:ℝ)+1 ≤ (N:ℝ)+2 := by exact_mod_cast (show m+1 ≤ N+2 by omega)
  have hb : (Ram.bits m:ℝ) ≤ 3*Real.log ((N:ℝ)+2) :=
    (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.log_mono_right
      (Nat.add_le_add_right hm 2)))).trans (bits_log N hl)
  have h : (10000:ℝ)*Ram.bits m ≤ ((N:ℝ)+2)^δ := by rw [pow_one] at ht; linarith
  rw [Real.rpow_add (by positivity),Real.rpow_one]
  unfold queries
  push_cast
  rw [mul_comm 10000,mul_assoc]
  exact mul_le_mul hm' h (by positivity) (by positivity)

theorem raw_values (hG : Raw.Names G N e) :
    ∀ v ∈ srcCells G ++ dstCells G, v ≤ (N+2)^(e+1) := by
  intro v hv
  simp only [srcCells,dstCells,List.mem_append,List.mem_ofFn] at hv
  rcases hv with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (hG i).1
  · exact (hG i).2

theorem single_width (hG : Raw.Names G N e) (hm : m ≤ N)
    (γ : ℕ) :
    wordSize γ (Compact.input (keys G)) ≤ Repeat.upper γ e * Ram.bits N := by
  rw [arrays]
  apply word_bound γ N (e+1)
  have hv : ∀ v ∈ [0,m] ++ srcCells G ++ dstCells G, v ≤ (N+2)^(e+1) := by
    rw [List.append_assoc]
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      exact le_trans (show v ≤ N+2 by omega) (Nat.le_self_pow (by omega) _)
    · exact raw_values hG _ h
  have hmax := fold_max_le hv
  have hlen : ([0,m] ++ srcCells G ++ dstCells G).length ≤ 8*(N+2) := by simp; omega
  have hs := hlen.trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow (by omega : e+1 ≠ 0) _))
  generalize (N+2)^(e+1) = z at hmax hs ⊢
  nlinarith

theorem size_mem : N ∈ input G weight N b A k := by simp [input]

theorem length_le (hm : m ≤ N) : (input G weight N b A k).length ≤ 8*(N+2) := by
  rw [input_length]; omega

theorem values_le (hG : Raw.Names G N e) (hm : m ≤ N) (hk : k ≤ m)
    (hb : b ≤ N) (hA : A ≤ N) :
    ∀ v ∈ input G weight N b A k, v ≤ (N+2)^(e+1) := by
  rw [input,List.append_assoc]
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    have hw : weight.toNat ≤ 1 := by cases weight <;> decide
    exact le_trans (show v ≤ N+2 by omega) (Nat.le_self_pow (by omega) _)
  · exact raw_values hG _ h

theorem integer_room (hγ : 4 ≤ γ) (hm : m ≤ N) (hR : 4 ≤ R)
    (ha : ∀ i, (a i).natAbs ≤ N) (hs : 1 + block R * 2 ≤ (N+2)^1) :
    let W := wordSize γ (input G weight N b A k)
    (∀ i, (a i).natAbs < 2^W) ∧ Repeat.Room (integer G a weight N b A k) W N R 2 := by
  let xs := input G weight N b A k
  let W := wordSize γ xs
  have hc : 1 ≤ γ := by omega
  have hv : N+2 ≤ xs.length + xs.foldr max 0 + 2 :=
    Nat.add_le_add_right ((le_fold_max size_mem).trans (Nat.le_add_left _ _)) _
  have hp : (N+2)^4 < 2^W :=
    ((Nat.pow_le_pow_left hv 4).trans
      (Nat.pow_le_pow_right (by omega) hγ)).trans_lt (pow_lt_two_pow_wordSize hc xs)
  have hW := (Nat.le_self_pow (by decide : 4 ≠ 0) (N+2)).trans_lt hp
  have hh : (integer G a weight N b A k).length ≤ (N+2)^4 := by
    have hp' : 8 ≤ (N+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 3
    rw [integer_length]
    exact (show 6+4*m ≤ 8*(N+2) by omega).trans
      ((Nat.mul_le_mul_right _ hp').trans_eq (pow_succ _ _).symm)
  have hm' : ∀ i, (a i).natAbs < 2^W :=
    fun i => (ha i).trans_lt ((show N < N+2 by omega).trans hW)
  refine ⟨hm',hh.trans_lt hp,?_,?_,?_,hs⟩
  · have ht := hh.trans ((Nat.pow_le_pow_right (by omega) hR).trans (below N R))
    unfold frontier
    omega
  · intro v hv
    simp only [integer,Perturb.signs,Perturb.mags,List.mem_append,List.mem_ofFn,
      Pi.neg_apply,Int.natAbs_neg] at hv
    rcases hv with (h | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · exact lt_two_pow_wordSize_of_mem hc h
    · change Perturb.sign (-a i) < 2^W
      unfold Perturb.sign
      split <;> omega
    · exact hm' _
  · rw [pow_one] at hs
    exact lt_trans (show block R < N+2 by omega) hW

end GraphicMI.Ram.PackCompare
