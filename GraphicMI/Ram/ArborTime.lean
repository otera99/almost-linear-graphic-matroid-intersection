module

public import GraphicMI.Ram.ArborBoot
public import GraphicMI.Ram.ArborQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compaction, initial spanning forest, nested packing calls and the
dense-set witness are all charged to this one search attempt. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Std CentroidRoots

theorem time_le {m N : ℕ} (T : ℕ) (hm : 2*m ≤ N) :
    initTime m + (Nat.clog 2 m+2)*(queryTime m T+1000*(m+1)) + emitTime m + 2000 ≤
      (Nat.clog 2 m+3)*(T+1000000*(m+1)*Ram.bits N^2) := by
  let B := 1000000*(m+1)*Ram.bits N^2
  have hb : 1 ≤ Ram.bits N := Nat.succ_pos _
  have hc : Nat.clog 2 (m+m) ≤ Ram.bits N := Nat.clog_le_of_le_pow
    (le_trans (by omega : m+m ≤ N+2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)
  have hl : Nat.log 2 (2*m) ≤ Ram.bits N :=
    (Nat.log_mono_right (show 2*m ≤ N+2 by omega)).trans (Nat.le_succ _)
  have h1 : 1 ≤ Ram.bits N^2 := Nat.one_le_pow _ _ hb
  have h2 : Ram.bits N ≤ Ram.bits N^2 := Nat.le_self_pow (by decide) _
  have he : Compact.cost (m+m) + 2 = Compact.bound m := by
    unfold Compact.cost Compact.bound msortCost
    ring
  have h₀ : initTime m + emitTime m + 2000 ≤ B := by
    unfold initTime emitTime ColorPath.cost Boot.bound B
    unfold Compact.bound at he ⊢
    nlinarith [Nat.mul_le_mul_left m (hc.trans h2),Nat.mul_le_mul_left m (hl.trans h2),
      Nat.mul_le_mul_left m h1]
  have hq : queryTime m T+1000*(m+1) ≤ T+B := by
    unfold queryTime B
    nlinarith [Nat.mul_le_mul_left m h1]
  have ht := Nat.mul_le_mul_left (Nat.clog 2 m+2) hq
  change _ ≤ (Nat.clog 2 m+2+1)*(T+B)
  rw [Nat.succ_mul (Nat.clog 2 m+2)]
  calc
    _ = (Nat.clog 2 m+2)*(queryTime m T+1000*(m+1)) + (initTime m+emitTime m+2000) := by ac_rfl
    _ ≤ _ := Nat.add_le_add ht (h₀.trans (Nat.le_add_left _ _))

end GraphicMI.Ram.ArborTrial
