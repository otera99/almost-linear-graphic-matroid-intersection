module

public import GraphicMI.Ram.ArborLoop

/-! Account for the unit-cost calls that implement adaptive branching. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM Fresh.Driver
open scoped ENNReal

variable {m T t i j k h n u v : ℕ} {P Q : ℝ≥0∞}

theorem add_budget (ha : (i : ℝ≥0∞) ≤ P + (u:ℝ≥0∞))
    (hb : (j : ℝ≥0∞) ≤ Q + (v:ℝ≥0∞)) :
    ((i+j:ℕ):ℝ≥0∞) ≤ P+Q + ((u+v:ℕ):ℝ≥0∞) := by
  rw [Nat.cast_add,Nat.cast_add]
  exact (add_le_add ha hb).trans_eq (by ac_rfl)

theorem pad (ha : (i:ℝ≥0∞) ≤ P + (u:ℝ≥0∞))
    (hh : j+u ≤ v+i) : (j:ℝ≥0∞) ≤ P + (v:ℝ≥0∞) := by
  have hl : (j:ℝ≥0∞)+u ≤ v+i := by exact_mod_cast hh
  apply (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top u)).mp
  rw [add_comm (u:ℝ≥0∞)]
  exact hl.trans ((add_le_add_right ha _).trans_eq (by ac_rfl))

def endTime (m T : ℕ) := 2*allowance m T + emitTime m+900
def midTime (m T t : ℕ) := allowance m T-100 + duration m T t

theorem end_reject
    (ha : (i:ℝ≥0∞) ≤ P + ((queryTime m T+argsSize (Arg.ask Arg.lower)+4:ℕ):ℝ≥0∞)) :
    ((i+2:ℕ):ℝ≥0∞)+1 ≤ P + (endTime m T:ℝ≥0∞) := by
  have hh : argsSize (Arg.ask Arg.lower) ≤ 30 := by decide
  rw [← Nat.cast_succ]
  exact pad ha (by unfold endTime allowance; omega)

theorem end_charge
    (ha : (i:ℝ≥0∞) ≤ P + ((queryTime m T+argsSize (Arg.ask Arg.lower)+4:ℕ):ℝ≥0∞))
    (hb : (j:ℝ≥0∞) ≤ Q + ((queryTime m T+argsSize Arg.upper+4:ℕ):ℝ≥0∞))
    (hk : k ≤ emitTime m+100) :
    ((i+(j+k):ℕ):ℝ≥0∞)+1 ≤ P+Q + (endTime m T:ℝ≥0∞) := by
  have hh : argsSize (Arg.ask Arg.lower) + argsSize Arg.upper ≤ 60 := by decide
  rw [← Nat.cast_succ]
  exact pad (add_budget ha hb) (by unfold endTime allowance; omega)

theorem mid_reject
    (ha : (i:ℝ≥0∞) ≤ P + ((queryTime m T+argsSize (Arg.ask Arg.mid)+4:ℕ):ℝ≥0∞)) :
    ((i+2:ℕ):ℝ≥0∞)+1 ≤ P + (midTime m T t:ℝ≥0∞) := by
  have hh : argsSize (Arg.ask Arg.mid) ≤ 30 := by decide
  rw [← Nat.cast_succ]
  exact pad ha (by unfold midTime allowance; omega)

theorem mid_charge
    (ha : (i:ℝ≥0∞) ≤ P + ((queryTime m T+argsSize (Arg.ask Arg.mid)+4:ℕ):ℝ≥0∞))
    (hb : (j:ℝ≥0∞) ≤ Q + ((duration m T t+80:ℕ):ℝ≥0∞))
    (hk : k ≤ 30*m+80) :
    ((i+(k+(3+j+1)+1):ℕ):ℝ≥0∞)+1 ≤ P+Q + (midTime m T t:ℝ≥0∞) := by
  have hh : argsSize (Arg.ask Arg.mid) ≤ 30 := by decide
  rw [← Nat.cast_succ]
  exact pad (add_budget ha hb) (by unfold midTime allowance; omega)

theorem ret_bound {as' : List Expr}
    (h : (i:ℝ≥0∞)+1 ≤ P+(duration m T t:ℝ≥0∞)+((argsSize as'+4:ℕ):ℝ≥0∞))
    (ha : argsSize as' ≤ 70) : (i:ℝ≥0∞) ≤ P + ((duration m T t+80:ℕ):ℝ≥0∞) := by
  rw [add_assoc,← Nat.cast_add] at h
  exact (self_le_add_right _ _).trans
    (h.trans (add_le_add_right (Nat.cast_le.mpr (by omega)) _))

theorem base_bound (t : ℕ) : endTime m T + Arg.test.size + 1 ≤ duration m T t := by
  have h : 2*allowance m T ≤ (t+2)*allowance m T := Nat.mul_le_mul_right _ (by omega)
  have ht : Arg.test.size ≤ 10 := by decide
  unfold duration endTime; omega

theorem step_bound : midTime m T t + Arg.test.size+1 ≤ duration m T (t+1) := by
  have ht : Arg.test.size ≤ 10 := by decide
  unfold midTime duration
  rw [show t+1+2=t+2+1 by omega,Nat.succ_mul (t+2)]
  unfold allowance; omega

end GraphicMI.Ram.ArborTrial
