module

public import GraphicMI.Ram.ForestRoundSpace
public import GraphicMI.Ram.AllocSplit

/-! Both calls accept compact endpoint, root, and current mask columns.
The initialized portion of memory is preserved apart from the masks. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction Project

wram_def pair (hier go : ℕ)
    (m,n,r,H,o,h,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,base,K,r1,J,r2,A,a,b) {
  c := H*n
  d := H*r
  p1 := base+c
  b1 := p1+c
  x := b1+c
  e2 := base+(3*c+(3*n+8*m+12*c))
  p2 := e2+d
  b2 := p2+d
  y := b2+d
  z := e2+(3*d+(3*r+8*m+12*d))
  u := hier(H,n,m,i,j1,f1,root1,base,p1,b1,x)
  u := hier(H,r,m,i2,j2,f2,root2,e2,p2,b2,y)
  endPos := go(m,n,r,H,o,h,k,l,N,i,j1,f1,base,p1,b1,i2,j2,f2,e2,p2,b2,s,t,z,K,r1,J,r2,A,a,b)
  return endPos
}

wram_def split (hier go : ℕ)
    (m,n,H,o,h,k,l,N,i,j1,f1,roots,f2,s,t,j,z,base,K,r1,J,r2,A,a,b) {
  c := H*n
  p1 := base+c
  b1 := p1+c
  x := b1+c
  e2 := base+(3*c+(3*n+8*m+12*c))
  p2 := e2+c
  b2 := p2+c
  y := b2+c
  v := e2+(3*c+(3*n+8*m+12*c))
  u := hier(H,n,m,i,j1,f1,roots,base,p1,b1,x)
  u := hier(H,n,m,i,j1,f2,roots,e2,p2,b2,y)
  endPos := go(m,n,H,o,h,k,l,N,i,j1,f1,base,p1,b1,f2,e2,p2,b2,s,t,j,z,v,K,r1,J,r2,A,a,b)
  return endPos
}

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
  (ht : G.SpanningForest T)

noncomputable def pairSpec (hu : H.SpanningForest U) (C : CostBuffer m)
    (k l a b : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b] ∧
      finish (next n r m N base) (pad m N)+(pairData L R C k l 0 0).encode.length+
        2^(wordSize c (pairData L R C k l 0 0).encode+1)+2 ≤ 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * Assn.free base (2^w-base)
  post _ args res :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b] ∧
      res = finish (next n r m N base) (pad m N)+(pairData L R C k l 0 0).encode.length+1+
        2^wordSize c (pairData L R C k l 0 0).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (next n r m N base ↦ L.g) * (next n r m N base+1 ↦ R.g) *
    Assn.list (next n r m N base+2+pad m N+pad m N+pad m N) xs * Assn.free res (2^w-res)

noncomputable def splitSpec (hu : G.SpanningForest U) (C D : CostBuffer m)
    (k l a b : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args :=
    let L := X.stage ht
    let R := X.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ) (base : ℕ),
    ⌜args = [m,n,levels N,L.o,R.o,k,l,N,i,j1,f1,roots,f2,C.s,C.t,D.s,D.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b] ∧
      finish (next n n m N base) (pad m N)+(splitData L R C D k l 0 0).encode.length+
        2^(wordSize c (splitData L R C D k l 0 0).encode+1)+2 ≤ 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list roots (column n X.roots) * C.mem * D.mem * Assn.free base (2^w-base)
  post _ args res :=
    let L := X.stage ht
    let R := X.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ) (base : ℕ),
    ⌜args = [m,n,levels N,L.o,R.o,k,l,N,i,j1,f1,roots,f2,C.s,C.t,D.s,D.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b] ∧
      res = finish (next n n m N base) (pad m N)+(splitData L R C D k l 0 0).encode.length+1+
        2^wordSize c (splitData L R C D k l 0 0).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    Assn.list roots (column n X.roots) * C.mem * D.mem *
    (next n n m N base ↦ L.g) * (next n n m N base+1 ↦ R.g) *
    Assn.list (next n n m N base+2+pad m N+pad m N+pad m N) xs * Assn.free res (2^w-res)

end GraphicMI.Ram.ForestRound
