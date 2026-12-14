module

public import GraphicMI.Ram.PackRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Accounting for one weighted split and all its recursive calls. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM Fresh.Driver CentroidRoots
open scoped ENNReal

variable {N b A k m i w j D : ℕ}

theorem start (x : Addr) (hm : m ≤ N) (hk : k ≤ m) (hd : 19 ≤ D)
    (hx : x.base ≤ frontier N D j) :
    x.out m k ≤ frontier N D (j+1) := by
  apply Project.advance_small _ hd hx
  unfold Addr.out Addr.root Addr.mask Addr.hdr Addr.env Child.space
  have : N+2 ≤ (N+2)^2 := Nat.le_self_pow (by decide) _
  omega

theorem steps (C : Machine N b A) (hk : 2 ≤ k) (hu : k ≤ N)
    (hs : 8*(C.B+1) ≤ N) :
    1+C.B+C.fuel (k/2)+C.fuel (k-k/2) ≤ (N+2)^2 := by
  rw [← C.fuel_split hk,show (N+2)^2 = N*N+4*N+4 by ring]
  have h := Nat.mul_le_mul (show k-1 ≤ N by omega) (by omega : C.B+1 ≤ N)
  unfold Machine.fuel
  omega

theorem units (hi : i ≤ m) (hk : k ≤ m) (hm : m ≤ N) :
    Machine.units (Nat.clog 2 k) i k ≤ 8*(Ram.bits N+1)*(m+1) := by
  have h := Nat.mul_le_mul ((Nat.clog_mono_right 2 (hk.trans hm)).trans (PackingBudget.depth N)) hi
  unfold Machine.units
  rw [show 8*(Ram.bits N+1)*(m+1) = 8*(Ram.bits N*m) + 8*Ram.bits N+8*m+8 by ring]
  omega

theorem launch_le (hi : i ≤ m) (hm : m+m ≤ N) :
    launchTime m i + 600 ≤ 1000000*(m+1)*Ram.bits N^3 + 1000*w + 1000*b := by
  have hc := Nat.mul_le_mul hi ((Nat.clog_mono_right 2 ((Nat.add_le_add hi hi).trans hm)).trans
    (PackingBudget.depth N))
  have hl := Nat.mul_le_mul hi ((Nat.log_mono_right (b := 2) (show 2*i ≤ N by omega)).trans
    (show Nat.log 2 N ≤ Ram.bits N by unfold Ram.bits; apply Nat.le_succ_of_le; exact Nat.log_mono_right (by omega)))
  have hb : 1 ≤ Ram.bits N := Nat.succ_pos _
  have h₁ := Nat.mul_le_mul_left (m+1) (Nat.le_self_pow (by decide : 3 ≠ 0) (Ram.bits N))
  have h₂ := Nat.mul_le_mul_left m hb
  rw [Nat.add_mul,one_mul] at h₁
  unfold launchTime normTime UnitEnv.time Boot.bound Compact.bound
  rw [Nat.mul_assoc 1884,Nat.mul_assoc 90,Nat.mul_assoc 1000000]
  omega

theorem body_cost {u v z : ℕ} {B T S U : ℝ≥0∞}
    (h₁ : u ≤ launchTime m i + 11) (h₂ : (v:ℝ≥0∞) ≤ B + argsSize Arg.node)
    (h₃ : (z:ℝ≥0∞) ≤ T + argsSize Arg.verify) (h : B+T+100 ≤ S+U) :
    ((u+(Arg.count.size+1+(v+(z+2+1)+1)+1)+1:ℕ):ℝ≥0∞)+1 ≤
      S+U+((launchTime m i+600:ℕ):ℝ≥0∞) := by
  have hh : argsSize Arg.node + argsSize Arg.verify + (u+Arg.count.size+8) ≤ launchTime m i+600 := by
    have := Arg.verify_size
    have := Arg.node_size
    have := Arg.count_size
    omega
  calc
    _ = (v:ℝ≥0∞)+z+((u+Arg.count.size+8:ℕ):ℝ≥0∞) := by
      rw [← Nat.cast_succ,← Nat.cast_add,← Nat.cast_add]
      congr 1
      omega
    _ ≤ B+argsSize Arg.node + (T+argsSize Arg.verify) + ((u+Arg.count.size+8:ℕ):ℝ≥0∞) :=
      add_le_add (add_le_add h₂ h₃) le_rfl
    _ = (B+T)+((argsSize Arg.node+argsSize Arg.verify+(u+Arg.count.size+8):ℕ):ℝ≥0∞) := by
      simp only [Nat.cast_add]
      ac_rfl
    _ ≤ _ := add_le_add ((le_self_add).trans h) (Nat.cast_le.mpr hh)

end GraphicMI.Ram.PackTrial
