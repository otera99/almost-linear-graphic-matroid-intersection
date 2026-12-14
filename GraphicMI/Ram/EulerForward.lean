module

public import GraphicMI.Ram.EulerClosed
public import GraphicMI.Ram.EulerColumns

/-! Produce both Euler endpoint columns from the wiring for one side.
The offset is zero and all arcs use their forward orientation. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep

variable {m o g : ℕ}

wram_def forward (side plain copyP : ℕ) (a,m,o,g,s,t,u,v,src,dst) {
  mid := side(a,0,0,m,o,g,1,0,s,t,u,v)
  stop := plain(mid,m,0,0,1,1,1)
  q := copyP(a,(stop-a)/15,src,dst)
  return q
}

def forwardSpec (w m o g : ℕ) : Spec (SideBuffer m o g) where
  pre L args := ⨆ (a : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [a,m,o,g,L.s,L.t,L.u,L.v,src,dst] ∧
      a+(sideLen m o g+m)*15 < 2^w ∧ sideSize m o g < 2^w⌝ *
      L.mem * Assn.free a ((sideLen m o g+m)*15) *
      Assn.list src (List.replicate (sideLen m o g+m) 0) *
      Assn.list dst (List.replicate (sideLen m o g+m) 0)
  post L args r := ⨆ (a : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [a,m,o,g,L.s,L.t,L.u,L.v,src,dst] ∧ r = 0⌝ *
      L.mem * Assn.list src ((rows L.W).map MinCostFlow.Edge.tail) *
      Assn.list dst ((rows L.W).map MinCostFlow.Edge.head)

set_option maxHeartbeats 800000 in
theorem forward_meets {p : Program} {w f side plain wr copyP : ℕ}
    (hw : 15 < 2^w) (hp : p.procs[f]? = some (forward side plain copyP))
    (hs : Meets w p side ((sideSpec m o g w).withCost fun _ _ => 150*sideLen m o g+340))
    (ha : p.procs[plain]? = some (plainArcs wr)) (hr : p.procs[wr]? = some writeArc)
    (hc : p.procs[copyP]? = some unpack) :
    Meets w p f ((forwardSpec w m o g).withCost fun _ _ => 200*(sideLen m o g+m)+500) := by
  have hp' := plainArcs_meets (w := w) ha hr
  sep_enter L with hfit hsize
  have hx := unpack_meets (rows L.W) hw hc
  have hlen := size L.W
  have hzero := List.length_replicate (n := sideLen m o g+m) (a := (0 : ℕ))
  have hrev : false.toNat = 0 := rfl
  have hjoin := join_arcs a (L.W.rows 1 0 0 false) (List.ofFn (plainRow m 0 0 1 1 1))
  rw [Wiring.rows_length] at hjoin
  unfold sideSize at hsize
  sep_apply split_arcs a (sideLen m o g) m
  sep_apply SideBuffer.mem.eq_def L
  sep_step from (false,L.W)
  subst_vars
  sep_step from m
  sep_apply hjoin
  sep_apply (SideBuffer.mem.eq_def L).symm
  sep_step from (List.replicate (sideLen m o g+m) 0,List.replicate (sideLen m o g+m) 0)
  sep_run

end GraphicMI.Ram.Project
