module

public import GraphicMI.Ram.ForestRoundSpec
public import GraphicMI.Ram.TrialRead

/-! Decode one exchange draw from the immutable tape, reset the
temporary word, and invoke the pair or split procedure. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction Project

wram_def tick (pick pairP splitP : ℕ)
    (m,n,r,H,o,h,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,j,z,base,K,r1,J,r2,A,seed,pos,div,tmp,flag) {
  a := pick(seed,pos,div,tmp)
  b := mem[tmp]
  mem[tmp] := 0
  if flag {
    endPos := splitP(m,n,H,o,h,k,l,N,i,j1,f1,root1,f2,s,t,j,z,base,K,r1,J,r2,A,a,b)
    return endPos
  }
  endPos := pairP(m,n,r,H,o,h,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,s,t,base,K,r1,J,r2,A,a,b)
  return endPos
}

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
  (ht : G.SpanningForest T)

noncomputable def tickPairSpec (hu : H.SpanningForest U) (C : CostBuffer m)
    (k l : ℕ) (draws : List ℕ) (pos div : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,0,0,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,pos,div,tmp,0] ∧
      finish (next n r m N base) (pad m N)+(pairData L R C k l 0 0).encode.length+
        2^(wordSize c (pairData L R C k l 0 0).encode+1)+2 ≤ 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem *
    (tmp ↦ 0) * Assn.list seed draws * Assn.free base (2^w-base)
  post _ args res :=
    let L := X.stage ht
    let R := Y.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (root1 : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (root2 : ℕ) (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,k,l,N,i,j1,f1,root1,i2,j2,f2,root2,C.s,C.t,0,0,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,pos,div,tmp,0] ∧
      res = finish (next n r m N base) (pad m N)+(pairData L R C k l 0 0).encode.length+1+
        2^wordSize c (pairData L R C k l 0 0).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list i2 (EntryScan.names H.src) * Assn.list j2 (EntryScan.names H.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    Assn.list root1 (column n X.roots) * Assn.list root2 (column r Y.roots) *
    C.mem * (next n r m N base ↦ L.g) * (next n r m N base+1 ↦ R.g) *
    Assn.list (next n r m N base+2+pad m N+pad m N+pad m N) xs *
    (tmp ↦ 0) * Assn.list seed draws * Assn.free res (2^w-res)

noncomputable def tickSplitSpec (hu : G.SpanningForest U) (C D : CostBuffer m)
    (k l : ℕ) (draws : List ℕ) (pos div : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args :=
    let L := X.stage ht
    let R := X.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ) (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,n,levels N,L.o,R.o,k,l,N,i,j1,f1,roots,i,j1,f2,roots,C.s,C.t,D.s,D.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,pos,div,tmp,1] ∧
      finish (next n n m N base) (pad m N)+(splitData L R C D k l 0 0).encode.length+
        2^(wordSize c (splitData L R C D k l 0 0).encode+1)+2 ≤ 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Assn.list roots (column n X.roots) * C.mem * D.mem *
    (tmp ↦ 0) * Assn.list seed draws * Assn.free base (2^w-base)
  post _ args res :=
    let L := X.stage ht
    let R := X.stage hu
    ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (roots : ℕ) (f2 : ℕ) (base : ℕ) (seed : ℕ) (tmp : ℕ),
    ⌜args = [m,n,n,levels N,L.o,R.o,k,l,N,i,j1,f1,roots,i,j1,f2,roots,C.s,C.t,D.s,D.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,seed,pos,div,tmp,1] ∧
      res = finish (next n n m N base) (pad m N)+(splitData L R C D k l 0 0).encode.length+1+
        2^wordSize c (splitData L R C D k l 0 0).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    Assn.list roots (column n X.roots) * C.mem * D.mem *
    (next n n m N base ↦ L.g) * (next n n m N base+1 ↦ R.g) *
    Assn.list (next n n m N base+2+pad m N+pad m N+pad m N) xs *
    (tmp ↦ 0) * Assn.list seed draws * Assn.free res (2^w-res)

end GraphicMI.Ram.ForestRound
