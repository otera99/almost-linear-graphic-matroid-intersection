module

public import GraphicMI.Ram.PairArcs

/-! A split starts at one common choice node per label and has two
priced blocks, one for each destination. Each block may have a different
perturbation even when the unperturbed weights coincide. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep

variable {m o g h j : ℕ}

def splitEdges (L : SideBuffer m o g) (R : SideBuffer m h j) (C D : CostBuffer m)
    (k l M : ℕ) :=
  let b := m+1+sideSize m o g
  List.ofFn (plainRow m m 0 0 1 1) ++
    (doubleRows L R k l M (m+1) false ++
    ([arcRow (m+1) b M 0] ++ (C.labels 0 (m+1) ++ D.lastRows 0 b m M)))

def splitLen (m o g h j : ℕ) := m + (doubleLen m o g h j + (1 + (m+(m+1))))

@[simp] theorem length_splitEdges (L : SideBuffer m o g) (R : SideBuffer m h j)
    (C D : CostBuffer m) (k l M : ℕ) :
    (splitEdges L R C D k l M).length = splitLen m o g h j := by
  simp only [splitEdges,splitLen,List.length_append,List.length_ofFn,List.length_singleton,
    double_length,CostBuffer.len,CostBuffer.lastLen]

theorem split_join (L : SideBuffer m o g) (R : SideBuffer m h j)
    (C D : CostBuffer m) (k l M dst : ℕ) :
    let b := m+1+sideSize m o g
    let a := dst+m*15+doubleLen m o g h j*15
    Assn.list dst (arcListWords (List.ofFn (plainRow m m 0 0 1 1))) *
    Assn.list (dst+m*15) (arcListWords (doubleRows L R k l M (m+1) false)) *
    Assn.list a (arcWords (arcRow (m+1) b M 0)) *
    Assn.list (a+15) (arcListWords (List.ofFn (labelRow 0 (m+1) C.z))) *
    Assn.list (a+15+m*15) (arcListWords (D.lastRows 0 b m M)) =
    Assn.list dst (arcListWords (splitEdges L R C D k l M)) := by
  simp only [splitEdges,arcListWords_append,Assn.list_append,arcListWords_length,
    List.length_ofFn,double_length,arcListWords_one,arcWords_length,CostBuffer.len,mul_assoc]
  rfl

wram_def splitArcs (plain both wr labels finish : ℕ)
    (dst,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y,r,z) {
  dst := plain(dst,m,m,0,0,1,1)
  dst := both(dst,m+1,0,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d)
  q := m+1+(1+(m+(o+(g+g))))
  dst := wr(dst,m+1,q,M,0,0)
  dst := labels(dst,m,0,m+1,x,y)
  dst := finish(dst,m,0,q,r,z,m,M)
  return dst
}

def splitSpec (w m o g h j : ℕ) :
    Spec (SideBuffer m o g × SideBuffer m h j × CostBuffer m × CostBuffer m) where
  pre := fun (L,R,C,D) args => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t,D.s,D.t] ∧
      dst+splitLen m o g h j*15 < 2^w ∧ m+1+sideSize m o g+sideSize m h j < 2^w⌝ *
    L.mem * R.mem * C.mem * D.mem * Assn.free dst (splitLen m o g h j*15)
  post := fun (L,R,C,D) args rr => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t,D.s,D.t] ∧
      rr = dst+splitLen m o g h j*15⌝ *
    L.mem * R.mem * C.mem * D.mem * Assn.list dst (arcListWords (splitEdges L R C D k l M))

set_option maxHeartbeats 1000000 in
theorem splitArcs_meets {p : Program} {w f plain both wr labels finish : ℕ}
    (hp : p.procs[f]? = some (splitArcs plain both wr labels finish))
    (ha : p.procs[plain]? = some (plainArcs wr))
    (hd : Meets w p both ((doubleSpec w m o g h j).withCost fun _ _ => 150*doubleLen m o g h j+740))
    (hr : p.procs[wr]? = some writeArc) (hl : p.procs[labels]? = some (labelArcs wr))
    (hf : p.procs[finish]? = some (lastArcs labels wr)) :
    Meets w p f ((splitSpec w m o g h j).withCost fun _ _ => 150*splitLen m o g h j+1100) := by
  have hplain := plainArcs_meets (w := w) ha hr
  have hwrite := writeArc_meets (w := w) hr
  have hlabels := labelArcs_meets (w := w) (n := m) hl hr
  have hfinish := lastArcs_meets (w := w) (m := m) hf hl hr
  sep_enter ⟨L,R,C,D⟩ with hdst hw
  have hr' : false.toNat = 0 := rfl
  have hsr : 1+m ≤ sideSize m h j := by unfold sideSize; omega
  have hsl : 1+m ≤ sideSize m o g := by unfold sideSize; omega
  have hsize : 1+(m+(o+(g+g))) = sideSize m o g := rfl
  have hz : signWord 0 = 0 := rfl
  have hz' : (0:ℤ).natAbs = 0 := rfl
  unfold splitLen at hdst ⊢
  sep_apply split_arcs dst m (doubleLen m o g h j + (1 + (m+(m+1))))
  sep_apply split_arcs (dst+m*15) (doubleLen m o g h j) (1+(m+(m+1)))
  sep_apply split_arcs (dst+m*15+doubleLen m o g h j*15) 1 (m+(m+1))
  sep_apply split_arcs (dst+m*15+doubleLen m o g h j*15+15) m (m+1)
  sep_step from m
  sep_step from (false,L,R)
  sep_step
  subst_vars
  sep_step from (0:ℤ)
  sep_apply CostBuffer.mem.eq_def C
  sep_step from C.z
  sep_step from D
  sep_apply (CostBuffer.mem.eq_def C).symm
  have hj := split_join L R C D k l M dst
  dsimp only [sideSize] at hj
  sep_apply hj
  sep_run
  unfold splitLen
  omega

end GraphicMI.Ram
