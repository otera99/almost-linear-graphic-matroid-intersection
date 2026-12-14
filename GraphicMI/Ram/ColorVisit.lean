module

public import GraphicMI.Ram.ColorTwin
public import GraphicMI.Ram.ColorFlood
public import GraphicMI.Ram.Arena

/-! Duplicate the two columns in reverse order, then traverse both darts. -/

@[expose] public section
namespace GraphicMI.Ram.Twin
open WordRAM WordRAM.Sep WordRAM.Std

wram_def search (cp visit : ℕ) (n,m,x,e,a,out) {
  q := cp(x+m,a,m)
  q := cp(x,a+m,m)
  r := mem[x+e]
  q := visit(n,m+m,x,a,r,a+(m+m),out)
  return 0
}

def space (m n : ℕ) := (m+m)+(n+(m+m)+n)

variable {n m w f cp run : ℕ} (R : LGraph (Fin n) (Fin m)) (e : Fin m)

def searchSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (x : ℕ) (a : ℕ) (out : ℕ), ⌜args = [n,m,x,e.val,a,out] ∧
    x+m+m < 2^w ∧ a+space m n < 2^w⌝ *
    Assn.list x (srcCells R) * Assn.list (x+m) (dstCells R) *
    Assn.free a (space m n) * Assn.free out n
  post _ args z := ⨆ (x : ℕ) (a : ℕ) (out : ℕ), ⌜args = [n,m,x,e.val,a,out] ∧ z=0⌝ *
    Assn.list x (srcCells R) * Assn.list (x+m) (dstCells R) *
    Assn.list out (List.ofFn (visit R e))

theorem both_at (x : ℕ) (s t : Fin m → Fin n) :
    Assn.list x (Flood.column (both s t)) =
    Assn.list x (Flood.column s) * Assn.list (x+m) (Flood.column t) := by
  rw [column_both,Assn.list_append,Flood.column_length]

theorem split_space (a : ℕ) (m n : ℕ) :
    Assn.free a (space m n) = Assn.list a (List.replicate m 0) *
    Assn.list (a+m) (List.replicate m 0) * Assn.free (a+(m+m)) (n+(m+m)+n) := by
  rw [space,Assn.free_add',Assn.free_add' a m]; rfl

theorem join_left (x : ℕ) :
    Assn.list x (srcCells R) * Assn.list (x+m) (dstCells R) =
      Assn.list x (Flood.column (both R.src R.dst)) :=
  (both_at x _ _).symm

theorem join_right (x : ℕ) :
    Assn.list x (dstCells R) * Assn.list (x+m) (srcCells R) =
      Assn.list x (Flood.column (both R.dst R.src)) :=
  (both_at x _ _).symm

set_option maxHeartbeats 1100000 in
theorem search_meets {p : Program} (hp : p.procs[f]? = some (search cp run))
    (hc : p.procs[cp]? = some copy) (hr : p.HasAt run (Flood.code run))
    (hw : n+(m+m)+2 < 2^w) :
    Meets w p f ((searchSpec R e w).withCost fun _ _ => 240*(n+2*m)+280) := by
  have hcopy := copy_meets (w := w) hc
  have hrun := Flood.run_meets (both R.src R.dst) (both R.dst R.src) (R.src e) hr hw
  have hs := src_length R
  have ht := dst_length R
  have hl := List.length_replicate (n := m) (a := (0:ℕ))
  have he : (srcCells R)[e.val]'(by simp) = (R.src e).val := by simp [srcCells]
  sep_enter ghost with hx ha
  unfold space at ha
  sep_apply split_space a m n
  sep_step from (dstCells R,List.replicate m 0)
  sep_step from (srcCells R,List.replicate m 0)
  sep_step
  sep_apply join_left R x
  sep_apply join_right R a
  sep_step from ()
  sep_apply (join_left R x).symm
  sep_run

end GraphicMI.Ram.Twin
