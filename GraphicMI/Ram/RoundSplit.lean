module

public import GraphicMI.Ram.RoundPair

/-! One split round, starting from two sparse matrices. The network
result stays available to the caller after the masks have changed. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction

wram_def roundSplit (assembleP updateP : ℕ)
    (m,n,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,x,f2,e2,p2,b2,y,s,t,j,z,buf,dst,pos,info,K,r1,J,r2,A,a,b,z1,z2) {
  endPos := assembleP(m,n,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,x,f2,e2,p2,b2,y,s,t,j,z,buf,dst,pos,info)
  g := mem[info]
  q := mem[info+1]
  out := updateP(m,n,n,o,g,h,q,H,K,r1,J,r2,A,a,b,1,dst,f1,f2,x,y,z1,z2)
  return endPos
}

variable {m n N : ℕ} {G : LGraph (Fin n) (Fin m)}
    {U T : Finset (Fin m)} (L : Side G T N) (R : Side G U N)
    (C D : CostBuffer m) (k l : ℕ)

def roundSplitSpec (a b : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ) (z1 : ℕ) (z2 : ℕ),
    ⌜args = [m,n,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,x,f2,e2,p2,b2,y,C.s,C.t,D.s,D.t,buf,dst,pos,info,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b,z1,z2] ∧
      x+Wire.space m (cells n N) < 2^w ∧ y+Wire.space m (cells n N) < 2^w ∧
      buf+(fields (splitData L R C D k l x y)).length*3 < 2^w ∧
      pos+(splitData L R C D k l x y).encode.length+
        2^(wordSize c (splitData L R C D k l x y).encode+1)+2 ≤ 2^w ∧
      dst+xs.length < 2^w ∧ z1+space m L.o L.g < 2^w ∧ z2+space m R.o R.g < 2^w ∧
      levels N * L.o < 2^w ∧ levels N * R.o < 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Wire.sparse L e1 p1 b1 * Wire.sparse R e2 p2 b2 *
    Assn.free x (Wire.space m (cells n N)) * Assn.free y (Wire.space m (cells n N)) *
    C.mem * D.mem * (info ↦ 0) * (info+1 ↦ 0) *
    Assn.free buf ((fields (splitData L R C D k l x y)).length*3) *
    Assn.list dst (List.replicate (splitInstance (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells n N))) C D k l N).m 0) * Assn.free pos (2^w-pos) *
    Assn.free z1 (space m L.o L.g) * Assn.free z2 (space m R.o R.g)
  post _ args res := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ) (z1 : ℕ) (z2 : ℕ),
    ⌜args = [m,n,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,x,f2,e2,p2,b2,y,C.s,C.t,D.s,D.t,buf,dst,pos,info,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b,z1,z2] ∧
      res = pos+(splitData L R C D k l x y).encode.length+1+
        2^wordSize c (splitData L R C D k l x y).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    C.mem * D.mem * (info ↦ L.g) * (info+1 ↦ R.g) *
    Assn.list dst xs * Assn.free res (2^w-res)

set_option maxHeartbeats 2800000 in
theorem roundSplit_meets {p : Program} {w f assembleP updateP c t a b : ℕ} {xs : List ℕ}
    {S P : Finset (Fin m)}
    (hw : 15 < 2^w) (hp : p.procs[f]? = some (roundSplit assembleP updateP))
    (ha : Meets w p assembleP ((assembledSplitSpec L R C D k l w c xs).withCost fun _ _ => t))
    (hb : Meets w p updateP ((bothSpec L R xs k l a b 1 S P w).withCost fun _ _ =>
      total m L.o L.g R.o R.g k l)) :
    Meets w p f ((roundSplitSpec L R C D k l a b S P w c xs).withCost fun _ _ =>
      t + total m L.o L.g R.o R.g k l + 200) := by
  sep_enter u with hx hy hbuf hpos hd hz1 hz2 hl hr
  have he₁ := congrArg (Assn.list f1) (maskEq L)
  have he₂ := congrArg (Assn.list f2) (maskEq R)
  sep_apply he₁.symm
  sep_apply he₂.symm
  sep_apply (Wire.source.eq_def L i j1 f1).symm
  sep_step from ()
  sep_apply Wire.source.eq_def L i j1 f1
  sep_apply he₁
  sep_apply he₂
  iterate 2 sep_step
  subst_vars
  sep_step from ()
  sep_run

end GraphicMI.Ram.Project
