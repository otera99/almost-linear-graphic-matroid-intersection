module

public import GraphicMI.ScaledEulerUpdate

/-! Arithmetic decoding of the uniform scaled exchange index. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledExchange

open Gates.Layout

variable {d K : ℕ} (hd : 0 < d) (i : Fin (2*d*K))

theorem class_code : (updateIndex d K hd i).2.val = i.val % K := rfl

theorem code :
    Sum.elim Fin.val (fun j => 2^Nat.clog 2 d + j.val) (updateIndex d K hd i).1 =
      i.val / K := by
  let n := 2 ^ Nat.clog 2 d
  let a := n + (2*d-n)
  have h : a = 2*d := Nat.add_sub_of_le (scaled_sample_size hd).2.le
  let p := finCongr h.symm (finProdFinEquiv.symm i).1
  have ht : (finSumFinEquiv (updateIndex d K hd i).1).val = i.val / K := by
    change (finSumFinEquiv (finSumFinEquiv.symm p)).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  cases he : (updateIndex d K hd i).1 with
  | inl j => rw [he] at ht; exact ht
  | inr j => rw [he] at ht; exact ht

theorem take_sample (hi : i.val / K < 2^Nat.clog 2 d) :
    ∃ j, (updateIndex d K hd i).1 = .inl j ∧ j.val = i.val / K := by
  have ht := code hd i
  cases he : (updateIndex d K hd i).1 with
  | inl j =>
    rw [he] at ht
    exact ⟨j,rfl,ht⟩
  | inr j =>
    rw [he,Sum.elim_inr] at ht
    omega

theorem stay (hi : ¬ i.val / K < 2^Nat.clog 2 d) :
    ∃ j, (updateIndex d K hd i).1 = .inr j := by
  have ht := code hd i
  cases he : (updateIndex d K hd i).1 with
  | inl j =>
    rw [he,Sum.elim_inl] at ht
    omega
  | inr j => exact ⟨j,rfl⟩

end GraphicMI.Ram.ScaledExchange
