module

public import GraphicMI.Ram.Trim
import Mathlib.Tactic.Linarith

/-!
# Address and arithmetic bounds for deterministic arboricity verification

Safety uses only the machine width of the actual words, even for a
malformed payload. A separate estimate gives logarithmic words on
linearly many polynomial-size words.
-/

@[expose] public section
namespace GraphicMI.Ram.ArborCheck
open WordRAM Sampling

variable {n m e : ℕ} (G : LGraph (Fin n) (Fin m)) (raw : List ℕ)

def input := [m] ++ srcCells G ++ dstCells G ++ raw

def extra (n m : ℕ) := n + Peel.space n m m

@[simp] theorem input_length : (input G raw).length = 1+m+m+raw.length := by
  simp only [input,List.length_append,src_length,dst_length]
  rfl

theorem bound_size : Trim.size G ≤ (input G raw).foldr max 0 + 1 := by
  apply Finset.sup_le
  intro i _
  apply Nat.add_le_add_right
  apply le_fold_max
  cases i using Fin.addCases with
  | left j =>
    rw [Density.ends_left]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  | right j =>
    rw [Density.ends_right]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))

private theorem arithmetic {B k l m W : ℕ} (hb : 3 ≤ B) (hk : k ≤ B)
    (hl : l ≤ B) (hm : m ≤ B) (hw : B^4 < W) :
    2 < W ∧ 1+m+m+1+m+m+m < W ∧ l + extra k m < W ∧
      Peel.width k m m < W ∧ 2*m*m+2 < W := by
  have hp : 9 ≤ B^2 := Nat.pow_le_pow_left hb 2
  have hq : 4*B^2+10*B+12 < W := by
    have hu : 9*B^2 ≤ B^4 := by
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact Nat.mul_le_mul_right (B^2) hp
    nlinarith
  have ht := Nat.mul_le_mul hm hm
  have hu := Nat.mul_le_mul hm hk
  unfold extra Peel.space Peel.width
  refine ⟨by omega,by omega,?_,?_,?_⟩ <;> nlinarith

theorem fits :
    let xs := input G raw
    let W := 2^wordSize 4 xs
    2 < W ∧ 1+m+m+1+m+m+m < W ∧ xs.length + extra (Trim.size G) m < W ∧
      Peel.width (Trim.size G) m m < W ∧ 2*m*m+2 < W := by
  have hl := input_length G raw
  have hs := bound_size G raw
  exact arithmetic (by omega) (by omega) (by omega) (by omega)
    (pow_lt_two_pow_wordSize (by decide : 1 ≤ 4) (input G raw))

theorem width (hG : Raw.Names G m e) (hlen : raw.length ≤ 1+m+m+m)
    (hraw : ∀ v ∈ raw, v ≤ (m+2)^(e+1)) :
    wordSize 4 (input G raw) ≤ Repeat.upper 4 e * Ram.bits m := by
  have h0 : m ∈ input G raw := by simp [input]
  have hl : (input G raw).length ≤ 8*(m+2) := by rw [input_length]; omega
  refine (Repeat.interval h0 hl ?_ 4).2
  intro v hv
  simp only [input,List.mem_append,List.mem_singleton,srcCells,dstCells,List.mem_ofFn] at hv
  rcases hv with ((rfl|⟨i,rfl⟩)|⟨i,rfl⟩)|hv
  · exact le_trans (by omega : v ≤ v+2) (Nat.le_self_pow (by omega) _)
  · exact (hG i).1
  · exact (hG i).2
  · exact hraw _ hv

end GraphicMI.Ram.ArborCheck
