module

public import GraphicMI.ScaledLocalTime
public import GraphicMI.Encoding
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith

/-! The external solver takes signed integers in a variable-length limb
encoding. The runner copies the entire input, so the number of words
must be bounded separately from the largest word. -/

@[expose] public section
namespace GraphicMI.Ram
open MinCostFlow

def bits (N : ℕ) := Nat.log 2 (N+2) + 1

theorem below (N d : ℕ) : (N+2)^d ≤ 2 ^ (d * bits N) := by
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _

theorem signed_length {k N d : ℕ} (hk : 0 < k) (z : ℤ) (hz : z.natAbs ≤ (N+2)^d) :
    (encodeInt k z).length ≤ d * bits N + 3 := by
  have hb : 1 < 2^k := lt_of_le_of_lt hk Nat.lt_two_pow_self
  have h : (Nat.digits (2^k) z.natAbs).length ≤ d * bits N + 1 := by
    rw [Nat.digits_length_le_iff hb]
    exact (lt_of_le_of_lt (hz.trans (below N d)) (Nat.pow_lt_pow_right
      (by decide : 1 < 2) (Nat.lt_succ_self _))).trans_le (Nat.pow_le_pow_left hb _)
  simp only [encodeInt,List.length_cons]
  omega

private theorem length_flat {α : Type*} {l : List α} {f : α → List ℕ} {C : ℕ}
    (h : ∀ x ∈ l, (f x).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ C]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem instance_length {I : Instance} (hv : I.IsValid) {N d : ℕ}
    (hU : I.maxCapacity ≤ (N+2)^d) (hC : I.maxCost ≤ (N+2)^d) :
    I.encode.length ≤ localSize I * (3 * (d * bits N) + 11) := by
  have hk : 0 < I.limbWidth := Nat.succ_pos _
  let C := 3 * (d * bits N) + 11
  have ha : (I.edges.flatMap (Edge.encode I.limbWidth)).length ≤ I.m * C := by
    apply length_flat
    intro e he
    have cap : max e.lower.natAbs e.upper.natAbs ≤ (N+2)^d := by
      apply le_trans _ hU
      exact le_fold_max (List.mem_append_left _ (List.mem_map_of_mem he))
    have cost : e.cost.natAbs ≤ (N+2)^d := by
      apply le_trans _ hC
      exact le_fold_max (List.mem_map_of_mem he)
    have h₁ := signed_length hk _ ((le_max_left _ _).trans cap)
    have h₂ := signed_length hk _ ((le_max_right _ _).trans cap)
    have h₃ := signed_length hk _ cost
    simp only [Edge.encode,List.length_cons,List.length_append]
    unfold C
    omega
  have hd : (I.demand.flatMap (encodeInt I.limbWidth)).length ≤ I.n * C := by
    rw [← hv.2]
    apply length_flat
    intro z hz
    have he : z.natAbs ≤ (N+2)^d := by
      apply le_trans _ hU
      exact le_fold_max (List.mem_append_right _ (List.mem_map_of_mem hz))
    have h := signed_length hk z he
    unfold C
    omega
  change _ ≤ (I.n + I.m + 2) * C
  simp only [Instance.encode,List.length_cons,List.length_append,Nat.add_mul]
  have hc : 11 ≤ C := by unfold C; omega
  omega

theorem length_of_fits {I : Instance} (hv : I.IsValid) {N d : ℕ} {B : ℝ}
    (h : Fits N B d I) :
    I.encode.length ≤ localSize I * (3 * (d * bits N) + 11) := by
  have hu := h.2.2.1
  have hc := h.2.2.2
  apply instance_length hv
  · exact_mod_cast (show (I.maxCapacity : ℝ) ≤ (N + 2 : ℝ)^d by linarith)
  · exact_mod_cast (show (I.maxCost : ℝ) ≤ (N + 2 : ℝ)^d by linarith)

end GraphicMI.Ram
