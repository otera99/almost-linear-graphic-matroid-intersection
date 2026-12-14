module

public import GraphicMI.Ram.WriteArc

/-! A missing target is encoded by zero and an actual local target j by
j+1. Reversed arcs are needed on the left of the intersection network. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep GateOrder

def optIndex : Option ℕ → ℕ
  | none => 0
  | some j => j + 1

wram_def writeLink (wr : ℕ) (dst,off,rev,u,base,cap,j) {
  x := off + u
  y := off
  c := 0
  if j {
    y := off + base + (j-1)
    c := cap
  }
  if rev {
    z := wr(dst,y,x,c,0,0)
    return z
  } else {
    z := wr(dst,x,y,c,0,0)
    return z
  }
}

def linkSpec (w : ℕ) : Spec (Bool × Option ℕ) where
  pre := fun (rev,i) args => ⨆ (dst : ℕ) (off : ℕ) (u : ℕ) (base : ℕ) (c : ℕ),
    ⌜args = [dst,off,rev.toNat,u,base,c,optIndex i] ∧ dst+15 < 2^w ∧ off+u < 2^w ∧
      off+base+optIndex i < 2^w⌝ * Assn.free dst 15
  post := fun (rev,i) args r => ⨆ (dst : ℕ) (off : ℕ) (u : ℕ) (base : ℕ) (c : ℕ),
    ⌜args = [dst,off,rev.toNat,u,base,c,optIndex i] ∧ r = dst+15⌝ *
      Assn.list dst (arcWords (GateOrder.link off rev u base c i))

theorem writeLink_meets {p : Program} {w f wr : ℕ}
    (hp : p.procs[f]? = some (writeLink wr)) (hr : p.procs[wr]? = some writeArc) :
    Meets w p f ((linkSpec w).withCost fun _ _ => 110) := by
  have hwr := writeArc_meets (w := w) hr
  have hz : signWord 0 = 0 := rfl
  have hz' : (0:ℤ).natAbs = 0 := rfl
  sep_enter ⟨rev,i⟩ with hd hu hb
  cases rev <;> cases i <;>
    simp only [optIndex,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.add_assoc] at hb ⊢ <;>
    (repeat' first | sep_step from (0:ℤ) | sep_step)
  all_goals (subst_vars; simp [GateOrder.link,directed,Nat.add_assoc])

end GraphicMI.Ram
