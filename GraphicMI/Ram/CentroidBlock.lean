module

public import GraphicMI.Ram.CentroidScratch

/-! A layer with a single contiguous block of scratch storage. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Median EntryScan Dfs WordRAM WordRAM.Sep WordRAM.Std

wram_def packed (oneP : ℕ)
    (n,d,src,dst,fst,l,r,label,nxt,deg,key,child,tmp,ex,pa,br) {
  t1 := tmp+n
  t2 := t1+n
  t3 := t2+n
  t4 := t3+n
  t5 := t4+n
  t6 := t5+n
  t7 := t6+n
  t8 := t7+n
  t9 := t8+n
  t10 := t9+n
  u := oneP(n,d,src,dst,fst,l,r,label,nxt,deg,key,child,
    tmp,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,ex,pa,br)
  return 0
}

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (part : Fin n → Finset (Fin n)) (d : ℕ)

def packedSpec : Spec Unit where
  pre _ args :=
    ⨆ (src : ℕ) (dst : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (label : ℕ) (nxt : ℕ) (deg : ℕ)
      (g : ℕ) (child : ℕ) (tmp : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [n,d,src,dst,fst,l,r,label,nxt,deg,g,child,tmp,ex,pa,br]⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (Schedule.degree K.adj)) *
    Assn.list g (names key) * Assn.list child (List.replicate n 0) *
    Assn.list tmp (List.replicate (11*n) 0) *
    Assn.list ex (List.replicate n 0) * Assn.list pa (List.replicate n 0) *
    Assn.list br (List.replicate n 0)
  post _ args ret :=
    let t := Indexed.level some K.adj inc (blocks key K.adj)
    ⨆ (src : ℕ) (dst : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (label : ℕ) (nxt : ℕ) (deg : ℕ)
      (g : ℕ) (child : ℕ) (tmp : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [n,d,src,dst,fst,l,r,label,nxt,deg,g,child,tmp,ex,pa,br] ∧ ret = 0⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (Schedule.degree K.adj)) *
    Assn.list g (names key) * Assn.list child (names (Indexed.Assembly.rowKey G some t)) *
    Assn.list tmp (scratch D K key inc part) *
    Assn.list ex (Columns.exits t) * Assn.list pa (Columns.parents t d) * Assn.list br (Columns.branches t)

private theorem at_slot {n a z w : ℕ} (ha : a < 2^w)
    (h : 0 < (List.replicate n 0).length → z + (List.replicate n 0).length ≤ 2^w)
    (hz : z ≤ a+10*n) : z < 2^w := by
  simp only [List.length_replicate] at h
  omega

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 4500 in
theorem packed_meets (h : Good key n (after D K key inc part n))
    {M : Program} {w f oneP : ℕ} (_hw : 1 < 2^w)
    (hp : M.procs[f]? = some (packed oneP))
    (hm : Meets w M oneP ((oneSpec D K key inc part d).withCost fun _ _ => oneCost K)) :
    Meets w M f ((packedSpec D K key inc part d).withCost fun _ _ => oneCost K + 220) := by
  sep_enter
  have hh := zero_packet n tmp
  have hd := split_scratch D K key inc part h tmp
  unfold window at hh hd
  sep_apply hh
  sep_step
  iterate 9 sep_step
  sep_step from ()
  sep_apply hd.symm
  sep_run
  all_goals apply at_slot (a := tmp) (n := n) <;> first | assumption | omega

end GraphicMI.Ram.CentroidRoots.Sweep
