module

public import GraphicMI.Ram.WiringLayout

/-! A single subroutine produces the routing and exchange columns out of
a sparse centroid matrix. It returns the actual gate count to the caller. -/

@[expose] public section
namespace GraphicMI.Ram.CentroidRoots.Wire
open WordRAM WordRAM.Sep Sparse

wram_def prepare (labels make : ℕ) (L,n,m,src,dst,flag,e,pa,br,x) {
  c := L*n
  s := x+m
  t := s+m
  a := t+m
  b := a+m
  v := b+m
  ex := v+c
  up := ex+c
  lab := up+c
  g := labels(c,e,lab)
  g := make(L,n,m,src,dst,flag,e,pa,br,x,v,ex,up,s,t,a,b)
  return g
}

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (L : Side G T N)

def fullSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (e : ℕ) (pa : ℕ) (br : ℕ) (x : ℕ),
    ⌜args = [levels N,n,m,src,dst,flag,e,pa,br,x] ∧ x+space m (cells n N) < 2^w⌝ *
      source L src dst flag * sparse L e pa br * Assn.free x (space m (cells n N))
  post _ args g := ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (e : ℕ) (pa : ℕ) (br : ℕ) (x : ℕ),
    ⌜args = [levels N,n,m,src,dst,flag,e,pa,br,x] ∧ g = L.g⌝ *
      source L src dst flag * produced L x

def fullCost (n m N : ℕ) := cost n m N + 50*cells n N + 120

set_option maxHeartbeats 1800000 in
theorem prepare_meets {p : Program} {w f labels make : ℕ}
    (hw : 1 < 2^w) (hs : cells n N < 2^w)
    (hp : p.procs[f]? = some (prepare labels make))
    (hg : p.procs[labels]? = some GateScan.labels)
    (hm : Meets w p make ((spec L).withCost fun _ _ => cost n m N)) :
    Meets w p f ((fullSpec L w).withCost fun _ _ => fullCost n m N) := by
  have hlabels := GateScan.labels_meets (edge L.matrix) hw hs hg
  have hn : levels N*n = cells n N := rfl
  have hc : Prefix.count (edge L.matrix) (cells n N) = L.g := occupied _
  have ht := List.length_replicate (n := L.g) (a := (0:ℕ))
  sep_enter z with hfit
  rw [space_eq] at hfit
  unfold fullCost
  sep_apply source.eq_def L src dst flag
  sep_apply sparse.eq_def L e pa br
  sep_apply scratch x m (gates_le L)
  iterate 9 sep_step
  subst_vars
  sep_step from (List.replicate L.g 0)
  sep_apply congrArg (Assn.list (x+m+m+m+m+m+cells n N+cells n N+cells n N)) L.gateLabels
  sep_step from ()
  sep_apply (source.eq_def L src dst flag).symm
  have hout := produced.eq_def L x
  simp only [extra,SideBuffer.mem,Side.buffer,addr,ta,tb,out,cells] at hout
  sep_apply hout.symm
  sep_run

theorem fullCost_le (hn : n ≤ 2*m) :
    fullCost n m N ≤ 1000 * levels N * (m+1) := by
  have h1 : 1 ≤ levels N := Nat.le_add_right _ _
  have h2 : cells n N ≤ levels N * (2*m) := Nat.mul_le_mul_left _ hn
  unfold fullCost
  nlinarith [cost_le (N := N) hn]

end GraphicMI.Ram.CentroidRoots.Wire
