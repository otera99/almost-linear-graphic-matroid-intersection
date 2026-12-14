module

public import GraphicMI.Ram.Runner
import Mathlib.Tactic.Ring

/-! Reclaim all workspaces after a block of unsuccessful trials. The two
registers hold the immutable boundary and the moving free pointer. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM

def clearHeap (base top : ℕ) : Stmt :=
  .loop (.bin .lt (.reg base) (.reg top))
    (.seq (.assign top (.bin .sub (.reg top) (.const 1)))
      (.store (.reg top) (.const 0)))

theorem clearHeap_correct {w base top a n : ℕ} {p : Program} {ω : ℕ → Bool}
    {st : State} (hr : base ≠ top) (hw : 1 < 2^w) (ha : st.regs base = a)
    (hh : st.regs top = a+n) (hfit : a+n < 2^w) (hz : ZeroFrom st.mem (a+n)) :
    ∃ st', Runs w p ω (clearHeap base top) st .normal st' (12*n+4) ∧
      st'.regs = Function.update st.regs top a ∧ st'.pos = st.pos ∧
      (∀ i < a, st'.mem i = st.mem i) ∧ ZeroFrom st'.mem a := by
  induction n generalizing st with
  | zero =>
    refine ⟨st, runs_loop_iff.mpr (.inl ⟨?_, rfl, rfl, rfl⟩), ?_, rfl, fun _ _ => rfl, hz⟩
    · simp [Expr.eval, BinOp.eval, ha, hh]
    · rw [show a = st.regs top from hh.symm, Function.update_eq_self]
  | succ n ih =>
    let u := {st with regs := Function.update st.regs top (a+n)}
    let v := {u with mem := Function.update st.mem (a+n) 0}
    have h₁ : Runs w p ω (.assign top (.bin .sub (.reg top) (.const 1))) st .normal u 4 := by
      refine runs_assign_iff.mpr ⟨a+n, ?_, rfl, rfl, rfl⟩
      simp [Expr.eval, BinOp.eval, hw, hh, show a+n < 2^w by omega, ← Nat.add_assoc]
    have h₂ : Runs w p ω (.store (.reg top) (.const 0)) u .normal v 3 := by
      refine runs_store_iff.mpr ⟨a+n, 0, ?_, ?_, rfl, rfl, rfl⟩
      · simp [u, Expr.eval]
      · simp [Expr.eval]
    have hv : ZeroFrom v.mem (a+n) := by
      intro i hi
      by_cases he : i = a+n
      · simp [v, he]
      · exact (Function.update_of_ne he 0 st.mem).trans (hz i (by omega))
    obtain ⟨z,run,reg,pos,frame,hz'⟩ := ih (st := v)
      (by simp [v,u,hr,ha]) (by simp [v,u]) (by omega) hv
    refine ⟨z,runs_loop_iff.mpr (.inr (.inr ⟨1,v,8,12*n+4,?_,by decide,
      runs_seq_iff.mpr (.inr ⟨u,4,3,h₁,h₂,rfl⟩),run,?_⟩)),?_,pos,?_,hz'⟩
    · simp [Expr.eval,BinOp.eval,ha,hh,hw]
    · change 12*(n+1)+4 = 3 + 8 + (12*n+4) + 1
      omega
    · simp [reg,v,u]
    · intro i hi
      exact (frame i hi).trans (Function.update_of_ne (by omega : i ≠ a+n) 0 st.mem)

theorem frontier_poly (N D j r : ℕ) (hj : j ≤ (N+2)^r) :
    12 * frontier N D j + 4 ≤ (N+2)^(r + D*2 + 5) := by
  have hL : 2^bits N ≤ (N+2)^2 := by
    rw [bits,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (by omega)
  have hd : 2^(D*bits N) ≤ (N+2)^(D*2) := by
    rw [Nat.mul_comm D, pow_mul, Nat.mul_comm D, pow_mul]
    exact Nat.pow_le_pow_left hL _
  have hp : 1 ≤ (N+2)^(r+D*2) := Nat.pow_pos (by omega)
  have h : frontier N D j ≤ (N+2)^(r+D*2)*2 := by
    rw [frontier,pow_add,mul_assoc]
    have he : 1 ≤ 2^(D*bits N) := Nat.one_le_two_pow
    exact Nat.mul_le_mul hj (by omega)
  rw [pow_add _ (r+D*2)]
  have h32 : 32 ≤ (N+2)^5 := Nat.pow_le_pow_left (show 2 ≤ N + 2 by omega) 5
  exact le_trans (by omega : 12 * frontier N D j + 4 ≤ (N+2)^(r+D*2) * 32)
    (Nat.mul_le_mul_left _ h32)

end GraphicMI.Ram
