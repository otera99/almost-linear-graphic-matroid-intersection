module

public import GraphicMI.Ram.PriceOrdinary

/-! Emit one oriented residual row for the additional transshipment.
Capacities are the number of vertices times a positivity bit.
The sign of zero is preserved when reversing an arc. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

def residual (n u v c : ℕ) (z : ℤ) (x : ℕ) (rev : Bool) :=
  if rev then arcRow v u (n * min x 1) (-z) else arcRow u v (n * min (c-x) 1) z

theorem bit (x : ℕ) : 1-(1-x) = min x 1 := by omega

theorem negSign (z : ℤ) : 1-(1-z.natAbs)-signWord z = signWord (-z) := by
  unfold signWord
  split <;> split <;> omega

theorem cap_le (n x : ℕ) : n*(1-(1-x)) ≤ n := by
  rw [bit]
  exact (Nat.mul_le_mul_left n (min_le_right x 1)).trans_eq (Nat.mul_one n)

wram_def one (wr : ℕ) (dst,base,x,n,rev) {
  a := mem[base+2]
  b := mem[base+5]
  c := mem[base+11]
  s := mem[base+13]
  t := mem[base+14]
  if rev {
    last := wr(dst,b,a,n*(1-(1-x)),1-(1-t)-s,t)
  } else {
    last := wr(dst,a,b,n*(1-(1-(c-x))),s,t)
  }
  return last
}

def oneSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℤ × Bool) where
  pre := fun (a,b,c,z,rev) args => ⨆ (dst : ℕ) (base : ℕ) (x : ℕ) (n : ℕ),
    ⌜args = [dst,base,x,n,rev.toNat] ∧ dst+15 < 2^w ∧ n < 2^w⌝ *
    Assn.list base (arcWords (arcRow a b c z)) * Assn.free dst 15
  post := fun (a,b,c,z,rev) args r => ⨆ (dst : ℕ) (base : ℕ) (x : ℕ) (n : ℕ),
    ⌜args = [dst,base,x,n,rev.toNat] ∧ r = dst+15⌝ *
    Assn.list base (arcWords (arcRow a b c z)) *
    Assn.list dst (arcWords (residual n a b c z x rev))

set_option maxHeartbeats 1000000 in
theorem one_meets {w f wr : ℕ} {p : Program}
    (hp : p.procs[f]? = some (one wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((oneSpec w).withCost fun _ _ => 160) := by
  have hwr := writeArc_meets (w := w) hr
  sep_enter ⟨a,b,c,z,rev⟩ with hd hn
  have h₁ := (cap_le n x).trans_lt hn
  have h₂ := (cap_le n (c-x)).trans_lt hn
  sep_apply congrArg (Assn.list base) (arc_record a b c z)
  iterate 5 sep_step
  subst_vars
  sep_apply (congrArg (Assn.list base) (arc_record a b c z)).symm
  simp only [List.getElem_cons_zero,List.getElem_cons_succ]
  sep_step
  · obtain rfl : rev = true := by simpa using hcond
    sep_step from (-z)
    simp only [bit]
    sep_run
    simp [negSign]
  · obtain rfl : rev = false := by simpa using hcond
    sep_step from z
    simp only [bit]
    sep_run

end GraphicMI.Ram.PriceBuild
