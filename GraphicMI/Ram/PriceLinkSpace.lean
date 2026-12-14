module

public import GraphicMI.Ram.PriceLinkRound
public import GraphicMI.Ram.RoundSpace

/-!
# Reuse of the last two exchange buffers for price extraction

The six pads have the same sizes and locations as for a regular round.
Only the two slots used by the solvers depend on the actual gate
counts. The payload starts at a known offset in the final pad.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction
open Project (pad pad_side pair_fits slots)

wram_def alloc (go : ℕ)
    (m,n,r,H,o,h,N,i,j1,f1,e1,p1,b1,i2,j2,f2,e2,p2,b2,s,t,base,B,a,b) {
  d := (m+H*m+1)*512
  x := base+2
  y := x+d
  buf := y+d
  dst := buf+d
  src := dst+d
  out := src+d
  pos := out+d
  endPos := go(m,n,r,H,o,h,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,s,t,buf,dst,pos,base,B,a,b,src,out)
  return endPos
}

def allocCode (Q Q' : Program) (c c' f : ℕ) :=
  [alloc (f+1)] ++ lastCode Q Q' c c' (f+1)

def payloadAddr (base m N : ℕ) :=
  base+2+pad m N+pad m N+pad m N+pad m N+pad m N

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    (C : CostBuffer m) (a : Fin m → ℤ) (z : ℕ × ℕ) (B : ℕ)

theorem sizes (hn : n ≤ 2*m) (hr : r ≤ 2*m) :
    rawSize L R ≤ pad m N ∧ payloadSpace L R ≤ pad m N := by
  obtain ⟨_,_,ho,hg⟩ := pad_side L hn
  obtain ⟨_,_,hh,hq⟩ := pad_side R hr
  simp only [rawSize,payloadSpace,PriceBuild.packSize,PriceBuild.scratch,PriceBuild.size,
    rowSpace,pairNodes,sideSize,pairLen,doubleLen,sideLen,pad]
  omega

def allocSpec (I : Instance) (c c' W : ℕ) (xs ys : List ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,e1,p1,b1,i2,j2,f2,e2,p2,b2,
      C.s,C.t,base,B,z.1,z.2] ∧
      room (pairData L R C 1 1 0 0) c (Project.finish base (pad m N)) W ∧
      room I c' (next (pairData L R C 1 1 0 0) c (Project.finish base (pad m N))) W⌝ *
    Wire.source L i j1 f1 * Wire.source R i2 j2 f2 *
    Wire.sparse L e1 p1 b1 * Wire.sparse R e2 p2 b2 *
    C.mem * (negCosts a z).mem * Assn.free base (2^W-base)
  post _ args v := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,e1,p1,b1,i2,j2,f2,e2,p2,b2,
      C.s,C.t,base,B,z.1,z.2] ∧
      v = next I c' (next (pairData L R C 1 1 0 0) c (Project.finish base (pad m N)))⌝ *
    Wire.source L i j1 f1 * Wire.source R i2 j2 f2 *
    Wire.produced L (base+2) * Wire.produced R (base+2+pad m N) *
    C.mem * (negCosts a z).mem * (base ↦ L.g) * (base+1 ↦ R.g) *
    Assn.list (base+2+pad m N+pad m N+pad m N) xs *
    Assn.list (base+2+pad m N+pad m N+pad m N+pad m N+pad m N) ys * Assn.free v (2^W-v)

set_option maxHeartbeats 3000000 in
theorem alloc_meets {p : Program} {W f go c c' t : ℕ} {I : Instance} {xs ys : List ℕ}
    (hn : n ≤ 2*m) (hr : r ≤ 2*m) (hv : (pairData L R C 1 1 0 0).IsValid)
    (hp : p.procs[f]? = some (alloc go))
    (hgo : Meets W p go ((finalSpec L R C a z B I c c' W xs ys).withCost fun _ _ => t)) :
    Meets W p f ((allocSpec L R C a z B I c c' W xs ys).withCost fun _ _ => t+200) := by
  obtain ⟨ha,_,_,_⟩ := pad_side L hn
  obtain ⟨hb,_,_,_⟩ := pad_side R hr
  obtain ⟨hz,hy⟩ := sizes L R hn hr
  obtain ⟨hd,hf⟩ := pair_fits L R C hn hr hv
  sep_enter u with hpos hpos'
  have he : pairData L R C 1 1 0 0 = pairData L R C 1 1 (base+2) (base+2+pad m N) := rfl
  rw [he] at hf hd hpos hpos'
  have hh : Project.finish base (pad m N) < 2^W :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hpos)
  have hs := slots base ha hb hf hd hz hy hh.le
  have h512 : 512 < 2^W := by unfold Project.finish pad at hh; omega
  unfold Project.finish pad at *
  sep_apply hs
  iterate 8 sep_step
  subst_vars
  sep_step from ()
  have hpad : pad m N = (m+levels N*m+1)*512 := rfl
  sep_run
  exact hendPos

end GraphicMI.Ram.PriceLink
