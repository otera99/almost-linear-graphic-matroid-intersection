module

public import GraphicMI.Ram.BuildPair

/-! Produce the full split instance, recovering the number of edges
from the endpoint returned by the arc writer. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

variable {m o g h j : ℕ}

def splitNodes (m o g h j : ℕ) := m+1+(sideSize m o g + sideSize m h j)

wram_def buildSplit (arcs wrap : ℕ) (dst,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y,r,z) {
  stop := arcs(dst+6,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y,r,z)
  count := wrap(dst,m+1+((1+(m+(o+(g+g))))+(1+(m+(h+(j+j))))),(stop-(dst+6))/15)
  return count
}

def buildSplitSpec (w m o g h j : ℕ) :
    Spec (SideBuffer m o g × SideBuffer m h j × CostBuffer m × CostBuffer m) where
  pre := fun (L,R,C,D) args => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t,D.s,D.t] ∧
      15 < 2^w ∧ dst+rowSpace (splitNodes m o g h j) (splitLen m o g h j) < 2^w⌝ *
    L.mem * R.mem * C.mem * D.mem * Assn.free dst (rowSpace (splitNodes m o g h j) (splitLen m o g h j))
  post := fun (L,R,C,D) args rr => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t,D.s,D.t] ∧
      rr = (fields (splitInstance L R C D k l M)).length⌝ *
    L.mem * R.mem * C.mem * D.mem * Assn.list dst (Field.rows (fields (splitInstance L R C D k l M)))

def splitBuildTime (m o g h j : ℕ) :=
  150*splitLen m o g h j + 35*splitNodes m o g h j + 1300

set_option maxHeartbeats 1000000 in
theorem buildSplit_meets {p : Program} {w f arcs wrap dem : ℕ}
    (hp : p.procs[f]? = some (buildSplit arcs wrap))
    (ha : Meets w p arcs ((splitSpec w m o g h j).withCost fun _ _ => 150*splitLen m o g h j+1100))
    (hb : p.procs[wrap]? = some (wrapFields dem)) (hd : p.procs[dem]? = some writeDemands) :
    Meets w p f ((buildSplitSpec w m o g h j).withCost fun _ _ => splitBuildTime m o g h j) := by
  have hwrap := wrapFields_meets (w := w) (n := splitNodes m o g h j) hb hd
  sep_enter ⟨L,R,C,D⟩ with hw hfit
  have hn : splitNodes m o g h j = m+1+(sideSize m o g + sideSize m h j) := rfl
  have hn' : splitNodes m o g h j = m+1+((1+(m+(o+(g+g))))+(1+(m+(h+(j+j))))) := rfl
  have hl := length_splitEdges L R C D k l M
  unfold rowSpace at hfit
  unfold splitBuildTime
  sep_apply rowSpace_free dst (splitNodes m o g h j) (splitLen m o g h j)
  sep_step from (L,R,C,D)
  sep_step from (splitEdges L R C D k l M)
  sep_run
  exact hcount

end GraphicMI.Ram
