module

public import GraphicMI.Ram.NormalizeMask
public import GraphicMI.Ram.NormalizeSide

/-! A relocatable entry from raw endpoint columns for theorem 1.
Ranks, initial masks and representative tables are immutable inputs to
subsequent trials. The costs are accessed via the original labels. -/

@[expose] public section

namespace GraphicMI.Ram.Normalize

open WordRAM WordRAM.Sep CentroidRoots Child

wram_def main (markP sideP : ℕ) (m,s,t,u,v,sg,sz,base) {
  mask := base+2
  labels := mask+m
  x := labels+m
  y := x+(17*m+1)
  c := markP(m,s,t,u,v,mask,labels)
  n := sideP(m,s,t,mask,x)
  r := sideP(m,u,v,mask,y)
  mem[base] := n
  mem[base+1] := r
  return c
}

def block (f : ℕ) :=
  [main (f+1) (f+2),mark,side (f+3) (f+4),gather] ++ bootBlock (f+4)

def space (m : ℕ) := 36*m+4

def left (base m : ℕ) := base+2+m+m
def right (base m : ℕ) := left base m+(17*m+1)

def time (m c : ℕ) := 320*m+2*Boot.bound c+600

variable {n r m w f : ℕ} {p : Program} (G : LGraph (Fin n) (Fin m))
  (H : LGraph (Fin r) (Fin m)) (a : Fin m → ℤ)

noncomputable def mainSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ) (sg : ℕ) (sz : ℕ) (base : ℕ),
    ⌜args = [m,s,t,u,v,sg,sz,base] ∧ base+space m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells H) * Assn.list v (dstCells H) *
    Assn.list sg (Perturb.signs a) * Assn.list sz (Perturb.mags a) *
    Assn.free base (2^w-base)
  post _ args c :=
    let S := live G H
    ⨆ (s : ℕ) (t : ℕ) (u : ℕ) (v : ℕ) (sg : ℕ) (sz : ℕ) (base : ℕ),
    ⌜args = [m,s,t,u,v,sg,sz,base] ∧ c = S.card⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells H) * Assn.list v (dstCells H) *
    Assn.list sg (Perturb.signs a) * Assn.list sz (Perturb.mags a) *
    (base ↦ vertices G S) * (base+1 ↦ vertices H S) *
    Assn.list (base+2) (Restrict.bitmap S) *
    Assn.list (base+2+m) (Perturb.indices (Restrict.index S)) *
    initialized (graph G S) (left base m) (left base m+2*m) *
    initialized (graph H S) (right base m) (right base m+2*m) *
    Assn.free (base+space m) (2^w-(base+space m))

theorem reserve {base : ℕ} (h : base+space m < 2^w) :
    Assn.free base (2^w-base) =
      (base ↦ 0) * (base+1 ↦ 0) * Assn.free (base+2) m * Assn.free (base+2+m) m *
      Assn.free (left base m) (sideSpace m) * Assn.free (right base m) (sideSpace m) *
      Assn.free (base+space m) (2^w-(base+space m)) := by
  have he : 2^w-base = m+(m+(sideSpace m+(sideSpace m+(2^w-(base+space m)))))+1+1 := by
    unfold sideSpace space at *
    omega
  have hz : base+1+1+m+m+sideSpace m+sideSpace m = base+space m := by
    unfold space sideSpace
    omega
  rw [he,Assn.free_succ,Assn.free_succ]
  iterate 4 rw [Assn.free_add']
  rw [hz]
  simp only [mul_assoc]
  rfl

theorem linked (hp : p.HasAt f (block f)) : p.HasAt (f+4) (bootBlock (f+4)) := tail_at hp

set_option maxHeartbeats 2800000 in
theorem main_meets (hw : 17 < 2^w) (hp : p.HasAt f (block f)) :
    Meets w p f ((mainSpec G H a w).withCost fun _ _ => time m (live G H).card) := by
  have h0 : p.procs[f]? = some (main (f+1) (f+2)) := hp.head
  have h1 : p.procs[f+1]? = some mark := hp.get (i := 1) (by simp [block])
  have h2 : p.procs[f+2]? = some (side (f+3) (f+4)) := hp.get (i := 2) (by simp [block])
  have h3 : p.procs[f+3]? = some gather := hp.get (i := 3) (by simp [block])
  have hm := mark_meets G H (by omega : 2 < 2^w) h1
  have hL := side_meets G (live G H) (by omega : 7 < 2^w) h2 h3 (linked hp)
  sep_enter ghost with hx
  have hl : left base m+sideSpace m < 2^w := by unfold left sideSpace; unfold space at hx; omega
  have hr : right base m+sideSpace m < 2^w := by unfold right left sideSpace; unfold space at hx; omega
  have hs := reserve hx
  unfold right left at hs
  unfold left at hl
  unfold right left at hr
  sep_apply hs
  iterate 4 sep_step
  subst_vars
  sep_step from ()
  sep_step from ()
  clear hL
  have hR := side_meets H (live G H) (by omega : 7 < 2^w) h2 h3 (linked hp)
  sep_step from ()
  sep_apply show initialized (graph G (live G H)) (base+2+m+m) (base+2+m+m+2*m) =
    initialized (graph G (live G H)) (left base m) (left base m+2*m) from rfl
  sep_apply show initialized (graph H (live G H)) (base+2+m+m+(17*m+1)) (base+2+m+m+(17*m+1)+2*m) =
    initialized (graph H (live G H)) (right base m) (right base m+2*m) from rfl
  sep_run
  unfold time sideTime
  omega

end GraphicMI.Ram.Normalize
