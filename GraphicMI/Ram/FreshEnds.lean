module

public import GraphicMI.Ram.FreshOutput

/-! Direct leaf output and completion of an internal node. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep TrialSetup

wram_def putLeaf (x,slot,base,dst) {
  mem[dst] := mem[slot]
  mem[dst+1] := x
  mem[base] := mem[slot+1] == mem[slot]
  return base+1
}

wram_def putNode (mode,m,c,d,ans,y,z,last) {
  if mode {
    if c+d == m {
      mem[ans] := mem[y]*mem[z]
    }
    return last
  }
  mem[ans] := mem[y]*mem[z]
  return last
}

def finish (vs : List ℕ) (ret : ℕ) (P Q : Assn) : Spec Unit where
  pre _ args := ⌜args = vs⌝ * P
  post _ _ y := ⌜y = ret⌝ * Q

variable {w f : ℕ} {p : Program} (hw : 1 < 2^w)
include hw

theorem putLeaf_meets (hp : p.procs[f]? = some putLeaf)
    (x slot base dst m r : ℕ) (hb : base+1 < 2^w) :
    Meets w p f ((finish [x,slot,base,dst] (base+1)
      ((slot ↦ m) * (slot+1 ↦ r) * (base ↦ 0) * Assn.free dst 2)
      ((dst ↦ m) * (dst+1 ↦ x) * (base ↦ Child.leafResult 1 m r))).withCost
        fun _ _ => 48) := by
  sep_enter
  sep_apply Assn.free_succ dst 1
  sep_apply Assn.free_succ (dst+1) 0
  simp only [Child.leafResult,true_and]
  sep_run

theorem putNode_meets (hp : p.procs[f]? = some putNode)
    (mode m c d ans y z last a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : mode ≠ 0 → c+d ≤ m) :
    Meets w p f ((finish [mode,m,c,d,ans,y,z,last] last
      ((ans ↦ 0) * (y ↦ a) * (z ↦ b))
      (ans ↦ Child.verdict mode m c d a b)).withCost fun _ _ => 48) := by
  have hab : a*b ≤ 1 := Nat.mul_le_mul ha hb
  sep_enter
  unfold Child.verdict
  split <;> sep_run

end GraphicMI.Ram.Fresh.Driver
