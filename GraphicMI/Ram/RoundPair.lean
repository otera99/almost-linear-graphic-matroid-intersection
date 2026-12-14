module

public import GraphicMI.Ram.ProjectBlock

/-! One pair round, starting from two sparse matrices. The network
result stays available to the caller after the masks have changed. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction

wram_def roundPair (assembleP updateP : ℕ)
    (m,n,r,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,s,t,buf,dst,pos,info,K,r1,J,r2,A,a,b,z1,z2) {
  endPos := assembleP(m,n,r,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,s,t,buf,dst,pos,info)
  g := mem[info]
  q := mem[info+1]
  out := updateP(m,n,r,o,g,h,q,H,K,r1,J,r2,A,a,b,0,dst,f1,f2,x,y,z1,z2)
  return endPos
}

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {U T : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    (C : CostBuffer m) (k l : ℕ)

theorem maskEq : List.ofFn (Sparse.maskBit L.flags) = (CentroidRoots.bits T).toList := by
  rw [CentroidRoots.bits,Vector.toList_ofFn]
  apply congrArg List.ofFn
  funext i
  have hi := L.listed i
  simp only [treeLabels,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq] at hi
  exact if_congr hi rfl rfl

def roundPairSpec (a b : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ) (z1 : ℕ) (z2 : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,C.s,C.t,buf,dst,pos,info,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b,z1,z2] ∧
      x+Wire.space m (cells n N) < 2^w ∧ y+Wire.space m (cells r N) < 2^w ∧
      buf+(fields (pairData L R C k l x y)).length*3 < 2^w ∧
      pos+(pairData L R C k l x y).encode.length+
        2^(wordSize c (pairData L R C k l x y).encode+1)+2 ≤ 2^w ∧
      dst+xs.length < 2^w ∧ z1+space m L.o L.g < 2^w ∧ z2+space m R.o R.g < 2^w ∧
      levels N * L.o < 2^w ∧ levels N * R.o < 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Wire.sparse L e1 p1 b1 * Wire.sparse R e2 p2 b2 *
    Assn.free x (Wire.space m (cells n N)) * Assn.free y (Wire.space m (cells r N)) *
    C.mem * (info ↦ 0) * (info+1 ↦ 0) *
    Assn.free buf ((fields (pairData L R C k l x y)).length*3) *
    Assn.list dst (List.replicate (pairInstance (L.buffer (Wire.addr x m (cells n N))) (R.buffer (Wire.addr y m (cells r N))) C k l N).m 0) * Assn.free pos (2^w-pos) *
    Assn.free z1 (space m L.o L.g) * Assn.free z2 (space m R.o R.g)
  post _ args res := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ) (z1 : ℕ) (z2 : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,C.s,C.t,buf,dst,pos,info,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b,z1,z2] ∧
      res = pos+(pairData L R C k l x y).encode.length+1+
        2^wordSize c (pairData L R C k l x y).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    C.mem * (info ↦ L.g) * (info+1 ↦ R.g) *
    Assn.list dst xs * Assn.free res (2^w-res)

set_option maxHeartbeats 2800000 in
theorem roundPair_meets {p : Program} {w f assembleP updateP c t a b : ℕ} {xs : List ℕ}
    {S P : Finset (Fin m)}
    (hw : 15 < 2^w) (hp : p.procs[f]? = some (roundPair assembleP updateP))
    (ha : Meets w p assembleP ((assembledPairSpec L R C k l w c xs).withCost fun _ _ => t))
    (hb : Meets w p updateP ((bothSpec L R xs k l a b 0 S P w).withCost fun _ _ =>
      total m L.o L.g R.o R.g k l)) :
    Meets w p f ((roundPairSpec L R C k l a b S P w c xs).withCost fun _ _ =>
      t + total m L.o L.g R.o R.g k l + 200) := by
  sep_enter u with hx hy hbuf hpos hd hz1 hz2 hl hr
  have he₁ := congrArg (Assn.list f1) (maskEq L)
  have he₂ := congrArg (Assn.list f2) (maskEq R)
  sep_apply he₁.symm
  sep_apply he₂.symm
  sep_apply (Wire.source.eq_def L i j1 f1).symm
  sep_apply (Wire.source.eq_def R i2 j2 f2).symm
  sep_step from ()
  sep_apply Wire.source.eq_def L i j1 f1
  sep_apply Wire.source.eq_def R i2 j2 f2
  sep_apply he₁
  sep_apply he₂
  iterate 2 sep_step
  subst_vars
  sep_step from ()
  sep_run

end GraphicMI.Ram.Project
