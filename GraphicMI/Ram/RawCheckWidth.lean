module

public import GraphicMI.Ram.RawCheckLayout
public import GraphicMI.Ram.RawCheckMath
import Mathlib.Tactic.Linarith

/-! The verifier works on arbitrary candidate lengths and values.
A candidate supplied as words of the original machine needs only a
constant-factor increase of the word width. -/

@[expose] public section
namespace GraphicMI.Ram.Raw.Check
open WordRAM WordRAM.Sep WordRAM.Std ArborTrial

variable {n r m γ w : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A : ℕ) (raw : List ℕ)

theorem ge (xs : List ℕ) {d : ℕ} (h : d ∈ xs) : d ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem le (xs : List ℕ) {d : ℕ} (h : ∀ v ∈ xs, v ≤ d) : xs.foldr max 0 ≤ d := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact max_le (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem fits :
    let xs := words G H a N b A raw
    let W := 2 ^ wordSize 4 xs
    9 < W ∧ 4+9*m < W ∧ 4*A+1 < W ∧
    xs.length + scratch (vertices G) (vertices H) m < W ∧ SplitCheck.limit m (2*A) < W := by
  let xs := words G H a N b A raw
  let T := xs.length + xs.foldr max 0 + 2
  have hlen : xs.length = 4+6*m+raw.length := words_length ..
  have hA : A ≤ xs.foldr max 0 := ge xs (by simp [xs,words,inputWords])
  have hg : vertices G ≤ m+m := Compact.card_le _
  have hh : vertices H ≤ m+m := Compact.card_le _
  have ht : 6 ≤ T := by unfold T; omega
  have h₁ : m+1 ≤ T := by unfold T; omega
  have h₂ : A ≤ T := by unfold T; omega
  have hw : T^4 < 2 ^ wordSize 4 xs := pow_lt_two_pow_wordSize (by decide) xs
  have h₃ : 60*T ≤ T^4 := by
    rw [show (4 : ℕ) = 3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_right T ((show 60 ≤ 6^3 by decide).trans (Nat.pow_le_pow_left ht 3))
  have h₄ : 6*T^3 ≤ T^4 := by
    rw [show (4 : ℕ) = 3+1 by rfl,pow_succ T 3, Nat.mul_comm (T^3)]
    exact Nat.mul_le_mul_right _ ht
  have hl : SplitCheck.limit m (2*A) ≤ 6*T^3 := by
    have he : (m+1)*SplitCheck.cap m (2*A) ≤ T*(T*(2*T)+1) :=
      Nat.mul_le_mul h₁ (Nat.add_le_add_right (Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ h₂)) _)
    unfold SplitCheck.limit
    nlinarith [show T ≤ T^3 from Nat.le_self_pow (by decide) _]
  have hs : xs.length + scratch (vertices G) (vertices H) m ≤ 60*T := by
    unfold scratch SplitCheck.extra space T
    omega
  exact ⟨(show 9 ≤ 60*T by omega).trans_lt (h₃.trans_lt hw),
    (show 4+9*m ≤ 60*T by omega).trans_lt (h₃.trans_lt hw),
    (show 4*A+1 ≤ 60*T by omega).trans_lt (h₃.trans_lt hw),
    hs.trans_lt (h₃.trans_lt hw),hl.trans_lt (h₄.trans_lt hw)⟩

theorem cost_le : time (vertices G) (vertices H) m + 2 ≤ 32000*(m+1)*Ram.bits m := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+2)
  have hp : m+m ≤ 2^(Nat.log 2 (m+2)+1+1) := by rw [pow_succ]; omega
  have hc : Nat.clog 2 (m+m) ≤ Nat.log 2 (m+2)+2 := Nat.clog_le_of_le_pow hp
  have ht : Compact.cost (m+m) ≤ 8000*(m+1)*(Nat.log 2 (m+2)+1) := by
    unfold Compact.cost msortCost
    nlinarith [Nat.mul_le_mul_left m hc]
  have hg : vertices G ≤ 2*m := by rw [two_mul]; exact Compact.card_le _
  have hh : vertices H ≤ 2*m := by rw [two_mul]; exact Compact.card_le _
  unfold time Ram.bits
  nlinarith [SplitCheck.budget_le hg hh]

theorem width_aux (xs : List ℕ) (hγ : 1 ≤ γ)
    (hl : raw.length ≤ 2^wordSize γ xs) (hv : ∀ v ∈ raw, v ≤ 2*2^wordSize γ xs) :
    wordSize 4 (xs ++ raw) ≤ 16 * wordSize γ xs := by
  let W := wordSize γ xs
  have hw : 1 ≤ W := Nat.mul_pos hγ (Nat.succ_pos _)
  have ht : xs.length + xs.foldr max 0 + 2 < 2^W :=
    lt_of_le_of_lt (Nat.le_self_pow (by omega : γ ≠ 0) _) (pow_lt_two_pow_wordSize hγ xs)
  have hf : (xs ++ raw).foldr max 0 ≤ 2*2^W := by
    apply le
    intro v h
    rcases List.mem_append.mp h with h|h
    · have := ge xs h
      omega
    exact hv _ h
  have hs : (xs ++ raw).length + (xs ++ raw).foldr max 0 + 2 ≤ 2^(W+2) := by
    rw [List.length_append,pow_add,pow_two]
    change raw.length ≤ 2^W at hl
    omega
  have hj := (Nat.log_mono_right (b := 2) hs).trans_eq (Nat.log_pow (by decide) _)
  change 4*(Nat.log 2 ((xs ++ raw).length + (xs ++ raw).foldr max 0 + 2)+1) ≤ 16*W
  omega

theorem width (hγ : 1 ≤ γ)
    (hl : raw.length ≤ 2^wordSize γ (inputWords G H a N b A))
    (hv : ∀ v ∈ raw, v ≤ 2*2^wordSize γ (inputWords G H a N b A)) :
    wordSize 4 (words G H a N b A raw) ≤ 16 * wordSize γ (inputWords G H a N b A) :=
  width_aux raw _ hγ hl hv

theorem width_answer (hγ : 1 ≤ γ) (hr : Answer G H a A raw) :
    wordSize 4 (words G H a N b A raw) ≤ 16 * wordSize γ (inputWords G H a N b A) := by
  have hA : A < 2^wordSize γ (inputWords G H a N b A) :=
    lt_two_pow_wordSize_of_mem hγ (by simp [inputWords])
  have hs := length_lt_two_pow_wordSize hγ (inputWords G H a N b A)
  apply width G H a N b A raw hγ
  · have := hr.length
    rw [inputWords_length] at hs
    omega
  intro v hv
  rw [← hr.format,buffer] at hv
  simp only [SplitCheck.certificate,SplitCheck.fields,List.mem_append,List.mem_ofFn,
    SplitCheck.codes,Equiv.refl_apply,SplitCheck.indicator] at hv
  rcases hv with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩
  · have := hr.left i
    omega
  · have := hr.right i
    omega
  split <;> omega

end GraphicMI.Ram.Raw.Check
