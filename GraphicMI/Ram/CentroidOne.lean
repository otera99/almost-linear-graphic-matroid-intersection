module

public import GraphicMI.Ram.CentroidReset

/-! From one component column to the next, with exact sparse rows and
a scratch area of eleven words per compact vertex. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Median EntryScan Dfs WordRAM WordRAM.Sep WordRAM.Std

wram_def one (resetP groupP manyP advanceP : ℕ)
    (n,d,src,dst,fst,l,r,label,nxt,deg,key,child,sz,vol,seed,seen,seen2,a,ps,cs,ls,s,z,ex,pa,br) {
  u := resetP(n,d,s,z,pa)
  u := groupP(n,key,deg,sz,vol,seed)
  u := manyP(n,d,fst,l,r,label,nxt,key,sz,vol,seed,seen,seen2,a,ps,cs,ls,s,z,ex,pa,br)
  u := advanceP(n,src,dst,br,child)
  return 0
}

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (part : Fin n → Finset (Fin n)) (d : ℕ)

def oneSpec : Spec Unit where
  pre _ args :=
    ⨆ (src : ℕ) (dst : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (label : ℕ) (nxt : ℕ) (deg : ℕ)
      (g : ℕ) (child : ℕ) (sz : ℕ) (vol : ℕ) (seed : ℕ) (seen : ℕ) (seen2 : ℕ) (a : ℕ)
      (ps : ℕ) (cs : ℕ) (ls : ℕ) (mass : ℕ) (score : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [n,d,src,dst,fst,l,r,label,nxt,deg,g,child,sz,vol,seed,seen,seen2,a,ps,cs,ls,
      mass,score,ex,pa,br]⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (Schedule.degree K.adj)) *
    Assn.list g (names key) * Assn.list child (List.replicate n 0) *
    Assn.list sz (List.replicate n 0) * Assn.list vol (List.replicate n 0) *
    Assn.list seed (List.replicate n 0) * Assn.list seen (List.replicate n 0) *
    Assn.list seen2 (List.replicate n 0) * Assn.list a (List.replicate n 0) *
    Assn.list ps (List.replicate n 0) * Assn.list cs (List.replicate n 0) *
    Assn.list ls (List.replicate n 0) * Assn.list mass (List.replicate n 0) *
    Assn.list score (List.replicate n 0) * Assn.list ex (List.replicate n 0) *
    Assn.list pa (List.replicate n 0) * Assn.list br (List.replicate n 0)
  post _ args ret :=
    let b := after D K key inc part n
    let t := Indexed.level some K.adj inc (blocks key K.adj)
    ⨆ (src : ℕ) (dst : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (label : ℕ) (nxt : ℕ) (deg : ℕ)
      (g : ℕ) (child : ℕ) (sz : ℕ) (vol : ℕ) (seed : ℕ) (seen : ℕ) (seen2 : ℕ) (a : ℕ)
      (ps : ℕ) (cs : ℕ) (ls : ℕ) (mass : ℕ) (score : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [n,d,src,dst,fst,l,r,label,nxt,deg,g,child,sz,vol,seed,seen,seen2,a,ps,cs,ls,
      mass,score,ex,pa,br] ∧ ret = 0⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (Schedule.degree K.adj)) *
    Assn.list g (names key) * Assn.list child (names (Indexed.Assembly.rowKey G some t)) *
    Assn.list sz (List.ofFn (Schedule.size key n)) * Assn.list vol (List.ofFn (Schedule.volume key K.adj n)) *
    Assn.list seed (List.ofFn (Schedule.start key n)) *
    Assn.list seen (List.ofFn b.v) * Assn.list seen2 (List.ofFn b.u) *
    Assn.list a (List.ofFn b.a) * Assn.list ps b.xs * Assn.list cs b.ys * Assn.list ls b.zs *
    Assn.list mass (List.ofFn b.s) * Assn.list score (List.ofFn b.z) *
    Assn.list ex (Columns.exits t) * Assn.list pa (Columns.parents t d) * Assn.list br (Columns.branches t)

def oneCost := cost K + 251*n + 240

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4800 in
theorem one_meets {M : Program} {w f resetP groupP manyP advanceP : ℕ}
    (hw : 2 < 2^w) (hn : 4*n*n+n < 2^w) (hd : n+d < 2^w)
    (hb : budget K.adj Finset.univ < 2^w)
    (hp : M.procs[f]? = some (one resetP groupP manyP advanceP))
    (hr : M.procs[resetP]? = some reset) (hg : M.procs[groupP]? = some Schedule.group)
    (hm : Meets w M manyP ((spec D K key inc part d).withCost fun _ _ => cost K))
    (ha : M.procs[advanceP]? = some Columns.advance) :
    Meets w M f ((oneSpec D K key inc part d).withCost fun _ _ => oneCost K) := by
  have hw' : 1 < 2^w := by omega
  have hreset := reset_meets n d hw hn hd hr
  have hgroup := Schedule.group_meets key K.adj hw' (by omega) hb hg
  have hnext := Columns.advance_meets G (Indexed.level some K.adj inc (blocks key K.adj)) hw' ha
  have hz (t : ℕ) : List.replicate n t = List.ofFn (fun _ : Fin n => t) := by simp [List.ofFn_const]
  sep_enter
  sep_step from ()
  sep_step from ()
  sep_apply congrArg (Assn.list seen) (hz 0)
  sep_apply congrArg (Assn.list seen2) (hz 0)
  sep_apply congrArg (Assn.list a) (hz 0)
  sep_apply congrArg (Assn.list mass) (hz 1)
  sep_apply congrArg (Assn.list score) (hz (offset n))
  sep_apply congrArg (Assn.list ex) (empty_exits n m).symm
  sep_apply congrArg (Assn.list pa) (empty_parents n m d).symm
  sep_apply congrArg (Assn.list br) (empty_branches n m).symm
  sep_step from ()
  sep_step from (List.replicate n 0)
  sep_run
  unfold oneCost
  omega

end GraphicMI.Ram.CentroidRoots.Sweep
