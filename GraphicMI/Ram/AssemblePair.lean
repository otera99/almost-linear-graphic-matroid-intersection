module

public import GraphicMI.Ram.WiringProgram
public import GraphicMI.Ram.ReductionRound

/-! Link the two sparse layouts to the pair solver. The gate counts
returned by the wiring program are used to address the solver result. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver

wram_def assemblePair (wire solve : ℕ)
    (m,n,r,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,s,t,buf,dst,pos,info) {
  g := wire(H,n,m,i,j1,f1,e1,p1,b1,x)
  q := wire(H,r,m,i2,j2,f2,e2,p2,b2,y)
  mem[info] := g
  mem[info+1] := q
  left := x+m+m+m+m+m+H*n
  right := y+m+m+m+m+m+H*r
  endPos := solve(buf,dst,pos,m,o,g,h,q,k,l,N,x+m,x+m+m,left,left+H*n,y+m,y+m+m,right,right+H*r,s,t)
  return endPos
}

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {U T : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    (C : CostBuffer m) (k l : ℕ)

def pairData (x y : ℕ) :=
  pairInstance (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N))) C k l N

def assembledPairSpec (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,C.s,C.t,buf,dst,pos,info] ∧
      x+Wire.space m (cells n N) < 2^w ∧ y+Wire.space m (cells r N) < 2^w ∧
      buf+(fields (pairData L R C k l x y)).length*3 < 2^w ∧
      pos+(pairData L R C k l x y).encode.length+
        2^(wordSize c (pairData L R C k l x y).encode+1)+2 ≤ 2^w⌝ *
    Wire.source L i j1 f1 * Wire.source R i2 j2 f2 *
    Wire.sparse L e1 p1 b1 * Wire.sparse R e2 p2 b2 *
    Assn.free x (Wire.space m (cells n N)) * Assn.free y (Wire.space m (cells r N)) *
    C.mem * (info ↦ 0) * (info+1 ↦ 0) *
    Assn.free buf ((fields (pairData L R C k l x y)).length*3) *
    Assn.list dst (List.replicate (pairInstance (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N))) C k l N).m 0) * Assn.free pos (2^w-pos)
  post _ args res := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,C.s,C.t,buf,dst,pos,info] ∧
      res = pos+(pairData L R C k l x y).encode.length+1+
        2^wordSize c (pairData L R C k l x y).encode⌝ *
    Wire.source L i j1 f1 * Wire.source R i2 j2 f2 *
    Wire.produced L x * Wire.produced R y * C.mem * (info ↦ L.g) * (info+1 ↦ R.g) *
    Assn.list dst xs * Assn.free res (2^w-res)

set_option maxHeartbeats 2200000 in
theorem assemblePair_meets {p : Program} {w f wire solve c t : ℕ} {xs : List ℕ}
    (hw : 15 < 2^w) (hp : p.procs[f]? = some (assemblePair wire solve))
    (ha : Meets w p wire ((Wire.fullSpec L w).withCost fun _ _ => Wire.fullCost n m N))
    (hb : Meets w p wire ((Wire.fullSpec R w).withCost fun _ _ => Wire.fullCost r m N))
    (hs : ∀ x y, Meets w p solve ((pairSpec w c
      (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N)))
      C k l N xs).withCost fun _ _ => t)) :
    Meets w p f ((assembledPairSpec L R C k l w c xs).withCost fun _ _ =>
      Wire.fullCost n m N + Wire.fullCost r m N + t + 240) := by
  sep_enter u with hx hy hbuf hpos
  unfold pairData at hbuf hpos ⊢
  have hsx := hx
  have hsy := hy
  rw [Wire.space_eq] at hsx hsy
  have hn : levels N * n = cells n N := rfl
  have hn' : levels N * r = cells r N := rfl
  have hsolve := hs x y
  have hlen := List.length_replicate (n := (pairInstance (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N))) C k l N).m) (a := (0:ℕ))
  have save : True → Meets w p wire ((Wire.fullSpec R w).withCost fun _ _ => Wire.fullCost r m N) := fun _ => hb
  clear hb
  sep_step from ()
  clear ha
  have hr := save trivial
  sep_step from ()
  iterate 4 sep_step
  subst_vars
  sep_apply Wire.produced.eq_def L x
  sep_apply Wire.produced.eq_def R y
  sep_step from (List.replicate (pairInstance (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N))) C k l N).m 0)
  sep_apply (Wire.produced.eq_def L x).symm
  sep_apply (Wire.produced.eq_def R y).symm
  sep_run
  exact hendPos

end GraphicMI.Ram.Reduction
