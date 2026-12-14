module

public import GraphicMI.Ram.AllocPair

/-! Allocation and execution of a split round, with one free tail. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction

wram_def allocSplit (go : ℕ)
    (m,n,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,f2,e2,p2,b2,s,t,j,z,base,K,r1,J,r2,A,a,b) {
  d := (m+H*m+1)*512
  x := base+2
  y := x+d
  buf := y+d
  dst := buf+d
  z1 := dst+d
  z2 := z1+d
  pos := z2+d
  endPos := go(m,n,H,o,h,k,l,N,i,j1,f1,e1,p1,b1,x,f2,e2,p2,b2,y,s,t,j,z,buf,dst,pos,base,K,r1,J,r2,A,a,b,z1,z2)
  return endPos
}

variable {m n N : ℕ} {G : LGraph (Fin n) (Fin m)}
    {U T : Finset (Fin m)} (L : Side G T N) (R : Side G U N)
    (C D : CostBuffer m) (k l : ℕ)

def allocSplitSpec (a b : ℕ) (S P : Finset (Fin m)) (w c : ℕ) (xs : List ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ)
      (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ)
      (base : ℕ),
    ⌜args = [m,n,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,f2,e2,p2,b2,C.s,C.t,D.s,D.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b] ∧
      finish base (pad m N)+(splitData L R C D k l 0 0).encode.length+
        2^(wordSize c (splitData L R C D k l 0 0).encode+1)+2 ≤ 2^w⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits T).toList * Assn.list f2 (CentroidRoots.bits U).toList *
    Wire.sparse L e1 p1 b1 * Wire.sparse R e2 p2 b2 *
    C.mem * D.mem * Assn.free base (2^w-base)
  post _ args res := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ)
      (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ)
      (base : ℕ),
    ⌜args = [m,n,levels N,L.o,R.o,k,l,N,i,j1,f1,e1,p1,b1,f2,e2,p2,b2,C.s,C.t,D.s,D.t,base,
      classBudget N,Nat.clog 2 k,2^Nat.clog 2 k,Nat.clog 2 l,2^Nat.clog 2 l,a,b] ∧
      res = finish base (pad m N)+(splitData L R C D k l 0 0).encode.length+1+
        2^wordSize c (splitData L R C D k l 0 0).encode⌝ *
    Assn.list i (EntryScan.names G.src) * Assn.list j1 (EntryScan.names G.dst) *
    Assn.list f1 (CentroidRoots.bits S).toList * Assn.list f2 (CentroidRoots.bits P).toList *
    C.mem * D.mem * (base ↦ L.g) * (base+1 ↦ R.g) *
    Assn.list (base+2+pad m N+pad m N+pad m N) xs * Assn.free res (2^w-res)

set_option maxHeartbeats 3200000 in
theorem allocSplit_meets {p : Program} {w f go c t a b : ℕ} {xs : List ℕ}
    {S P : Finset (Fin m)}
    (hn : n ≤ 2*m) (hl : levels N * L.o < 2^w) (hu : levels N * R.o < 2^w)
    (hv : (splitData L R C D k l 0 0).IsValid)
    (hx : xs.length = (splitData L R C D k l 0 0).m)
    (hp : p.procs[f]? = some (allocSplit go))
    (hgo : Meets w p go ((roundSplitSpec L R C D k l a b S P w c xs).withCost fun _ _ => t)) :
    Meets w p f ((allocSplitSpec L R C D k l a b S P w c xs).withCost fun _ _ => t+200) := by
  obtain ⟨ha,hz,_,_⟩ := pad_side L hn
  obtain ⟨hb,hy,_,_⟩ := pad_side R hn
  obtain ⟨hd,hf⟩ := split_fits L R C D hn hv
  sep_enter u with hpos
  have he : splitData L R C D k l 0 0 = splitData L R C D k l (base+2) (base+2+pad m N) := rfl
  rw [he] at hf hd hx hpos
  have hxs := hx.le.trans hd
  unfold splitData at hd
  have hh : finish base (pad m N) < 2^w :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hpos)
  have hs := slots base ha hb hf hd hz hy hh.le
  have h512 : 512 < 2^w := by unfold finish pad at hh; omega
  unfold finish pad at *
  sep_apply hs
  iterate 8 sep_step
  subst_vars
  sep_step from ()
  have hpad := pad.eq_def m N
  sep_run
  exact hendPos

end GraphicMI.Ram.Project
