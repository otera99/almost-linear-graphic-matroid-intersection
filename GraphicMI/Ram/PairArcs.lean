module

public import GraphicMI.Ram.DoubleArcs
public import GraphicMI.Ram.LastArcs

/-! Assemble all the arcs of an intersection instance, including costs
and the return arc. This covers the scaled and unscaled cases. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep

variable {m o g h j : ℕ}

def pairEdges (L : SideBuffer m o g) (R : SideBuffer m h j) (C : CostBuffer m)
    (k l M : ℕ) :=
  doubleRows L R k l M 0 true ++ C.lastRows 1 (sideSize m o g) 0 M

def pairLen (m o g h j : ℕ) := doubleLen m o g h j + (m+1)

@[simp] theorem length_pairEdges (L : SideBuffer m o g) (R : SideBuffer m h j)
    (C : CostBuffer m) (k l M : ℕ) :
    (pairEdges L R C k l M).length = pairLen m o g h j := by
  rw [pairEdges,List.length_append,double_length,CostBuffer.lastLen]
  rfl

wram_def pairArcs (both finish : ℕ) (dst,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y) {
  dst := both(dst,0,1,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d)
  dst := finish(dst,m,1,1+(m+(o+(g+g))),x,y,0,M)
  return dst
}

def pairSpec (w m o g h j : ℕ) :
    Spec (SideBuffer m o g × SideBuffer m h j × CostBuffer m) where
  pre := fun (L,R,C) args => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t] ∧
      dst+pairLen m o g h j*15 < 2^w ∧ sideSize m o g+sideSize m h j < 2^w⌝ *
    L.mem * R.mem * C.mem * Assn.free dst (pairLen m o g h j*15)
  post := fun (L,R,C) args r => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t] ∧
      r = dst+pairLen m o g h j*15⌝ *
    L.mem * R.mem * C.mem * Assn.list dst (arcListWords (pairEdges L R C k l M))

theorem pairArcs_meets {p : Program} {w f both finish : ℕ}
    (hp : p.procs[f]? = some (pairArcs both finish))
    (hd : Meets w p both ((doubleSpec w m o g h j).withCost fun _ _ => 150*doubleLen m o g h j+740))
    (hl : Meets w p finish ((lastSpec m w).withCost fun _ _ => 100*m+110)) :
    Meets w p f ((pairSpec w m o g h j).withCost fun _ _ => 150*pairLen m o g h j+900) := by
  sep_enter ⟨L,R,C⟩ with hdst hw
  have hr : true.toNat = 1 := rfl
  have hsr : 1+m ≤ sideSize m h j := by unfold sideSize; omega
  unfold pairLen at hdst ⊢
  sep_apply split_arcs dst (doubleLen m o g h j) (m+1)
  sep_step from (true,L,R)
  have hsize : 1+(m+(o+(g+g))) = sideSize m o g := rfl
  sep_step from C
  have hj := join_arcs dst (doubleRows L R k l M 0 true) (C.lastRows 1 (sideSize m o g) 0 M)
  rw [double_length] at hj
  sep_apply hj
  sep_run
  unfold pairLen
  omega

end GraphicMI.Ram
