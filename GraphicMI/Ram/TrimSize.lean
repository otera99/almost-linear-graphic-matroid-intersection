module

public import GraphicMI.Ram.Trim
public import GraphicMI.Ram.BitmapCheck

/-! Compute the direct-address bound on the original edge columns. -/

@[expose] public section
namespace GraphicMI.Ram.Trim
open WordRAM WordRAM.Sep WordRAM.Std Density

variable {m n w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))

def bound (i : ℕ) := (earlier i).sup fun j => (ends G j).val+1

@[simp] theorem bound_zero : bound G 0 = 0 := by simp [bound]
@[simp] theorem bound_full : bound G (m+m) = size G := by simp only [bound,earlier_all,size]

theorem bound_step {i : ℕ} (hi : i < m+m) :
    bound G (i+1) = max ((Bitmap.names G)[i]'(by simp [hi])+1) (bound G i) := by
  rw [bound,earlier_succ ⟨i,hi⟩,Finset.sup_insert]
  simp only [bound,Bitmap.names,List.getElem_ofFn]

wram_def count (m,s) {
  z := 0
  for i in 0 .. m+m {
    if z < mem[s+i]+1 {
      z := mem[s+i]+1
    }
  }
  return z
}

def sizeSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ), ⌜args = [m,s] ∧ s+m+m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G)
  post _ args z := ⨆ (s : ℕ), ⌜args = [m,s] ∧ z = size G⌝ *
    Assn.list s (srcCells G) * Assn.list (s+m) (dstCells G)

theorem size_meets (hw : 2 < 2^w) (hs : size G < 2^w) (hp : p.procs[f]? = some count) :
    Meets w p f ((sizeSpec G w).withCost fun _ _ => 60*m+30) := by
  have he := Bitmap.names_length G
  sep_enter
  sep_apply Bitmap.columns G s
  sep_step
  sep_for fun i => ⟨[m,s,bound G i,i],i ≤ m+m,19*(m+m-i)+5,[Assn.list s (Bitmap.names G)]⟩
  · have hb := bound_step G hhi
    have hv : (Bitmap.names G)[i]'(by omega)+1 ≤ size G := by
      simpa only [Bitmap.names,List.getElem_ofFn,Nat.succ_le_iff] using fits G ⟨i,hhi⟩
    sep_run
  · sep_apply (Bitmap.columns G s).symm
    sep_run

end GraphicMI.Ram.Trim
