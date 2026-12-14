module

public import GraphicMI.Ram.TrialDrawTape

/-! # Decoding both update indices for one round -/

@[expose] public section
namespace GraphicMI.Ram.TrialDraw
open WordRAM WordRAM.Sep

wram_def indices (x,i,d,tmp) {
  if d {
    mem[tmp] := mem[x+i] % d
    return mem[x+i] / d
  }
  mem[tmp] := mem[x+(i+i+1)]
  return mem[x+(i+i)]
}

def indexSpec (xs : List ℕ) (i d a b : ℕ) : Spec ℕ where
  pre old args := ⨆ (x : ℕ) (tmp : ℕ),
    ⌜args = [x,i,d,tmp]⌝ * Assn.list x xs * (tmp ↦ old)
  post _ args y := ⨆ (x : ℕ) (tmp : ℕ),
    ⌜args = [x,i,d,tmp] ∧ y = a⌝ * Assn.list x xs * (tmp ↦ b)

variable {w f n t k l N : ℕ} {p : Program}
  (hp : p.procs[f]? = some indices)

include hp

theorem indices_ordinary (hw : 1 < 2^w) (τ : Fin t × Bool → Fin n) (i : Fin t) :
    Meets w p f ((indexSpec (classes τ) i.val 0 (τ (i,false)).val (τ (i,true)).val).withCost
      fun _ _ => 36) := by
  have ha : i.val+i.val < (classes τ).length := by rw [classes_length]; omega
  have hb : i.val+i.val+1 < (classes τ).length := by rw [classes_length]; omega
  have h₁ : (classes τ)[i.val+i.val] = (τ (i,false)).val := by
    simpa only [two_mul,Bool.toNat_false,Nat.add_zero] using class_cell τ i false
  have h₂ : (classes τ)[i.val+i.val+1] = (τ (i,true)).val := by
    simpa only [two_mul,Bool.toNat_true] using class_cell τ i true
  sep_enter old
  sep_run

theorem indices_scaled (τ : Fin t → Fin (scaledAlphabet k l N)) (i : Fin t) :
    let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm (τ i)
    Meets w p f ((indexSpec (values τ) i.val (2*l*classBudget N) z.1.val z.2.val).withCost
      fun _ _ => 36) := by
  let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm (τ i)
  have hd : 0 < 2*l*classBudget N := z.2.pos
  have hi : i.val < (values τ).length := by rw [values_length]; exact i.isLt
  obtain ⟨h₁,h₂⟩ := scaled_cell τ i
  dsimp only
  sep_enter old
  sep_run

end GraphicMI.Ram.TrialDraw
