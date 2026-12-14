module

public import GraphicMI.Ram.CentroidPointers
import Mathlib.Tactic.Ring

/-!
# Five passes from sparse rows to all gate-network columns on Word RAM

Both dense ID scans are shared by the gate pass and the two entry scans.
The four endpoint arrays use the exact representation of `wireArcs`.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Wire

open WordRAM WordRAM.Sep WordRAM.Std Sparse

wram_def build (indexP packP entryP : ℕ)
    (L,n,m,src,dst,flags,edge,parent,branch,u,v,ex,up,s,t,l,r) {
  N := L*n
  o := indexP(m,flags,u)
  g := indexP(N,edge,v)
  z := packP(N,edge,parent,u,v,ex,up)
  z := entryP(L,n,m,branch,v,src,dst,s,l)
  z := entryP(L,n,m,branch,v,dst,src,t,r)
  return g
}

def prog : Program := ⟨[build 1 2 3,Prefix.scan,GateScan.pack,EntryScan.entries 4,EntryScan.find]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable {n m N : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (L : Side G T N)

def spec : Spec Unit where
  pre _ args :=
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (e : ℕ) (pa : ℕ) (br : ℕ) (u : ℕ) (v : ℕ)
      (ex : ℕ) (up : ℕ) (s : ℕ) (t : ℕ) (l : ℕ) (r : ℕ),
    ⌜args = [levels N,n,m,src,dst,flag,e,pa,br,u,v,ex,up,s,t,l,r]⌝ *
    Assn.list src (EntryScan.names G.src) * Assn.list dst (EntryScan.names G.dst) *
    Assn.list flag (List.ofFn (maskBit L.flags)) *
    Assn.list e (List.ofFn (edge L.matrix)) * Assn.list pa (List.ofFn (Sparse.pa L.matrix)) *
    Assn.list br (List.ofFn (branch L.matrix)) *
    Assn.list u (List.replicate m 0) * Assn.list v (List.replicate (cells n N) 0) *
    Assn.list ex (List.replicate L.g 0) * Assn.list up (List.replicate L.g 0) *
    Assn.list s (List.replicate m 0) * Assn.list t (List.replicate m 0) *
    Assn.list l (List.replicate m 0) * Assn.list r (List.replicate m 0)
  post _ args k :=
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (e : ℕ) (pa : ℕ) (br : ℕ) (u : ℕ) (v : ℕ)
      (ex : ℕ) (up : ℕ) (s : ℕ) (t : ℕ) (l : ℕ) (r : ℕ),
    ⌜args = [levels N,n,m,src,dst,flag,e,pa,br,u,v,ex,up,s,t,l,r] ∧ k = L.g⌝ *
    Assn.list src (EntryScan.names G.src) * Assn.list dst (EntryScan.names G.dst) *
    Assn.list flag (List.ofFn (maskBit L.flags)) *
    Assn.list u (Prefix.indices (maskBit L.flags)) *
    Assn.list v (Prefix.indices (edge L.matrix)) *
    Assn.list ex (L.wiring.exits.map optIndex) * Assn.list up (L.wiring.parents.map optIndex) *
    Assn.list s ((L.wiring.starts false).map optIndex) *
    Assn.list t ((L.wiring.starts true).map optIndex) *
    Assn.list l (L.tagList false) * Assn.list r (L.tagList true)

def cost (n m N : ℕ) :=
  132 * cells n N + (108 * levels N + 392)*m + 340

set_option maxHeartbeats 2200000 in
theorem build_meets {p : Program} {w f indexP packP entryP findP : ℕ}
    (hw : 1 < 2^w) (hl : 2*levels N < 2^w) (hs : cells n N < 2^w) (hm : m < 2^w)
    (hp : p.procs[f]? = some (build indexP packP entryP))
    (hi : p.procs[indexP]? = some Prefix.scan) (hg : p.procs[packP]? = some GateScan.pack)
    (he : p.procs[entryP]? = some (EntryScan.entries findP))
    (hf : p.procs[findP]? = some EntryScan.find) :
    Meets w p f ((spec L).withCost fun _ _ => cost n m N) := by
  let b := maskBit L.flags
  let a := edge L.matrix
  let q := Prefix.rank a
  have htree := Prefix.scan_meets b hw hm hi
  have hpack := GateScan.pack_meets a (Sparse.pa L.matrix) (Prefix.rank b) q hw hs
    (edge_le _) (pa_lt _) hg
  have hleft := EntryScan.entries_meets (branch L.matrix) q G.src G.dst L.shape.layer
    hw hl L.first he hf
  have hocc : Prefix.count a (cells n N) = L.g := occupied _
  have hsz : levels N * n = cells n N := rfl
  have htag₁ := L.start_tags false
  have htag₂ := L.start_tags true
  have hstart₁ := L.start_ids false
  have hstart₂ := L.start_ids true
  simp only [ends,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at htag₁ htag₂ hstart₁ hstart₂
  sep_enter
  sep_step
  subst N_1
  sep_step from (List.replicate m 0)
  clear htree
  have hgate := Prefix.scan_meets a hw hs hi
  sep_step from (List.replicate (cells n N) 0)
  sep_step from (List.replicate L.g 0,List.replicate L.g 0)
  sep_step from (List.replicate m 0,List.replicate m 0)
  clear hleft
  have hright := EntryScan.entries_meets (branch L.matrix) q G.dst G.src L.shape.layer
    hw hl L.first_swapped he hf
  sep_step from (List.replicate m 0,List.replicate m 0)
  sep_run
  all_goals first | exact L.exits | exact L.parents | (unfold cost levels; push_cast; ring_nf; omega)

theorem meets {w : ℕ}
    (hw : 1 < 2^w) (hl : 2*levels N < 2^w) (hs : cells n N < 2^w) (hm : m < 2^w) :
    Meets w prog 0 ((spec L).withCost fun _ _ => cost n m N) :=
  build_meets L (indexP := 1) (packP := 2) (entryP := 3) (findP := 4) hw hl hs hm rfl rfl rfl rfl rfl

theorem cost_le (hn : n ≤ 2*m) :
    cost n m N ≤ 764 * levels N * (m+1) := by
  have h1 : 1 ≤ levels N := by unfold levels; omega
  have h2 : cells n N ≤ levels N * (2*m) := Nat.mul_le_mul_left _ hn
  unfold cost
  nlinarith

end GraphicMI.Ram.CentroidRoots.Wire
