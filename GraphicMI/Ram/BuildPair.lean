module

public import GraphicMI.Ram.WrapFields

/-! Produce the full pair instance, recovering the number of edges
from the endpoint returned by the arc writer. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

variable {m o g h j : ℕ}

def rowSpace (n t : ℕ) := 6+t*15+n*3

theorem rowSpace_free (dst n t : ℕ) :
    Assn.free dst (rowSpace n t) =
    Assn.free dst 6 * Assn.free (dst+6) (t*15) * Assn.free (dst+6+t*15) (n*3) := by
  rw [rowSpace,Assn.free_add',Assn.free_add',← Nat.add_assoc dst]

theorem rowSpace_length (n : ℕ) (es : List Edge) :
    rowSpace n es.length = (fields (circulationRows n es)).length*3 := by
  rw [circulation_length,rowSpace]
  omega

def pairNodes (m o g h j : ℕ) := sideSize m o g + sideSize m h j

wram_def buildPair (arcs wrap : ℕ) (dst,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y) {
  stop := arcs(dst+6,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y)
  count := wrap(dst,(1+(m+(o+(g+g))))+(1+(m+(h+(j+j)))),(stop-(dst+6))/15)
  return count
}

def buildPairSpec (w m o g h j : ℕ) :
    Spec (SideBuffer m o g × SideBuffer m h j × CostBuffer m) where
  pre := fun (L,R,C) args => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t] ∧
      15 < 2^w ∧ dst+rowSpace (pairNodes m o g h j) (pairLen m o g h j) < 2^w⌝ *
    L.mem * R.mem * C.mem * Assn.free dst (rowSpace (pairNodes m o g h j) (pairLen m o g h j))
  post := fun (L,R,C) args rr => ⨆ (dst : ℕ) (k : ℕ) (l : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t] ∧
      rr = (fields (pairInstance L R C k l M)).length⌝ *
    L.mem * R.mem * C.mem * Assn.list dst (Field.rows (fields (pairInstance L R C k l M)))

def pairBuildTime (m o g h j : ℕ) :=
  150*pairLen m o g h j + 35*pairNodes m o g h j + 1100

set_option maxHeartbeats 1000000 in
theorem buildPair_meets {p : Program} {w f arcs wrap dem : ℕ}
    (hp : p.procs[f]? = some (buildPair arcs wrap))
    (ha : Meets w p arcs ((pairSpec w m o g h j).withCost fun _ _ => 150*pairLen m o g h j+900))
    (hb : p.procs[wrap]? = some (wrapFields dem)) (hd : p.procs[dem]? = some writeDemands) :
    Meets w p f ((buildPairSpec w m o g h j).withCost fun _ _ => pairBuildTime m o g h j) := by
  have hwrap := wrapFields_meets (w := w) (n := pairNodes m o g h j) hb hd
  sep_enter ⟨L,R,C⟩ with hw hfit
  have hn : pairNodes m o g h j = sideSize m o g + sideSize m h j := rfl
  have hn' : pairNodes m o g h j = (1+(m+(o+(g+g))))+(1+(m+(h+(j+j)))) := rfl
  have hl := length_pairEdges L R C k l M
  unfold rowSpace at hfit
  unfold pairBuildTime
  sep_apply rowSpace_free dst (pairNodes m o g h j) (pairLen m o g h j)
  sep_step from (L,R,C)
  sep_step from (pairEdges L R C k l M)
  sep_run
  exact hcount

end GraphicMI.Ram
