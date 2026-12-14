module

public import GraphicMI.Ram.CentroidSeries
public import GraphicMI.Ram.CentroidBlock

/-! Full loop over the hierarchy. Each layer uses a fresh part of the
preallocated scratch block. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search Median EntryScan Dfs WordRAM WordRAM.Sep WordRAM.Std

wram_def passes (packedP : ℕ)
    (L,n,src,dst,fst,l,r,label,nxt,deg,key,tmp,edge,parent,branch) {
  for i in 0 .. L {
    d := n*i
    u := packedP(n,d,src,dst,fst,l,r,label,nxt,deg,key+d,key+d+n,
      tmp+(11*n)*i,edge+d,parent+d,branch+d)
    skip
  }
  return 0
}

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (inc : Columns.Inc n m) (P : TreeCuts G T)
  (z : Vector ℕ n) (N : ℕ)

noncomputable def passesSpec : Spec Unit where
  pre _ args :=
    ⨆ (src : ℕ) (dst : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (label : ℕ) (nxt : ℕ) (deg : ℕ)
      (g : ℕ) (tmp : ℕ) (edge : ℕ) (parent : ℕ) (branch : ℕ),
    ⌜args = [levels N,n,src,dst,fst,l,r,label,nxt,deg,g,tmp,edge,parent,branch]⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (Schedule.degree K.adj)) *
    Assn.list g (names (root z) ++ List.replicate (n*levels N) 0) *
    Assn.list tmp (List.replicate (11*n*levels N) 0) *
    Assn.list edge (List.replicate (n*levels N) 0) * Assn.list parent (List.replicate (n*levels N) 0) *
    Assn.list branch (List.replicate (n*levels N) 0)
  post _ args ret :=
    let R := matrix K inc z N
    ⨆ (src : ℕ) (dst : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (label : ℕ) (nxt : ℕ) (deg : ℕ)
      (g : ℕ) (tmp : ℕ) (edge : ℕ) (parent : ℕ) (branch : ℕ),
    ⌜args = [levels N,n,src,dst,fst,l,r,label,nxt,deg,g,tmp,edge,parent,branch] ∧ ret = 0⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list label (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (Schedule.degree K.adj)) *
    Assn.list g (chunk (group K inc z N) (levels N+1)) *
    Assn.list tmp (chunk (slots D K inc P z N) (levels N)) *
    Assn.list edge (List.ofFn (Sparse.edge R)) * Assn.list parent (List.ofFn (Sparse.pa R)) *
    Assn.list branch (List.ofFn (Sparse.branch R))

def allCost := (oneCost K+330)*levels N+25

def Calls (M : Program) (w f : ℕ) := ∀ i, i < levels N →
  Meets w M f ((packedSpec D K (keys K inc z N i) inc ((K.hierarchy P).block i)
    (n*i)).withCost fun _ _ => oneCost K + 220)

private theorem ptr {w n base offset : ℕ} (hn : n = 0 → offset = 0)
    (h : base < 2^w)
    (h' : 0 < (List.replicate n 0).length → base+offset+(List.replicate n 0).length ≤ 2^w) :
    base+offset < 2^w := by
  rw [List.length_replicate] at h'
  by_cases h0 : n = 0
  · rwa [hn h0,add_zero]
  have := h' (by omega)
  omega

private theorem key_ptr {w n base i q : ℕ} (ha : base < 2^w)
    (hb : 0 < (List.replicate n 0).length → base+n*i+n+(List.replicate n 0).length ≤ 2^w)
    (hq : q ≤ base+n*i+n) : q < 2^w := by
  rw [List.length_replicate] at hb
  by_cases h : n = 0
  · simp [h] at hq
    exact hq.trans_lt ha
  have := hb (by omega)
  omega

variable {S : ℕ → ℕ}

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 4800 in
theorem passes_meets (h : CentroidRoots.Valid G S) (hs : ByHead K) (hl : Indexed.Labelled G T inc)
    {M : Program} {w f packedP : ℕ} (hw : 11 < 2^w) (hn : 11*n*levels N < 2^w)
    (hp : M.procs[f]? = some (passes packedP))
    (hc : Calls D K inc P (table n S) N M w packedP) :
    Meets w M f ((passesSpec D K inc P (table n S) N).withCost fun _ _ => allCost K N) := by
  let z := table n S
  have hg : ∀ i < levels N+1, (group K inc z N i).length = n :=
    fun _ _ => group_len ..
  have ht : ∀ i < levels N, (slots D K inc P z N i).length = 11*n :=
    fun _ hi => slots_len D K inc P N _ h hs hl hi
  have he : ∀ i < levels N, (ex K inc z N i).length = n := fun _ _ => ex_len ..
  have ha : ∀ i < levels N, (pa K inc z N i).length = n := fun _ _ => pa_len ..
  have hb : ∀ i < levels N, (br K inc z N i).length = n := fun _ _ => br_len ..
  have htotal : allCost K N = (oneCost K+330)*levels N+25 := rfl
  have hL : 1 ≤ levels N := by unfold levels; omega
  have hn' : 11*n < 2^w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hL) hn
  sep_enter
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[levels N,n,src,dst,fst,l,r,label,nxt,deg,g,tmp,edge,parent,branch,i,q.1,q.2],
      i ≤ levels N,(oneCost K+315)*(levels N-i)+6,
      [Assn.list src (names G.src),Assn.list dst (names G.dst),
       Assn.list fst (List.ofFn D.first),Assn.list l (names D.src),Assn.list r (names D.dst),
       Assn.list label (List.ofFn D.label),Assn.list nxt (List.ofFn D.next),
       Assn.list deg (List.ofFn (Schedule.degree K.adj)),
       Assn.list g (stream (levels N+1) n (group K inc z N) (i+1)),
       Assn.list tmp (stream (levels N) (11*n) (slots D K inc P z N) i),
       Assn.list edge (stream (levels N) n (ex K inc z N) i),
       Assn.list parent (stream (levels N) n (pa K inc z N) i),
       Assn.list branch (stream (levels N) n (br K inc z N) i)]⟩) with ⟨x,y⟩
  · have hh := hc i hhi
    have hd : 11*n*i < 2^w := (Nat.mul_le_mul_left (11*n) hhi.le).trans_lt hn
    have hd' : n*i < 2^w := (Nat.mul_le_mul_right i (by omega : n ≤ 11*n)).trans_lt hd
    have htr : (List.replicate (11*n) 0).length = 11*n := List.length_replicate
    have hnr : (List.replicate n 0).length = n := List.length_replicate
    have hgo := group_next K inc z N i hhi
    sep_apply key_split _ hg hhi g
    sep_apply separate _ ht hhi tmp
    sep_apply separate _ he hhi edge
    sep_apply separate _ ha hhi parent
    sep_apply separate _ hb hhi branch
    sep_step
    sep_step from ()
    sep_apply congrArg (Assn.list (g+n*i+n)) hgo.symm
    sep_apply (key_join _ hg hhi g).symm
    sep_apply (combine _ ht hhi tmp).symm
    sep_apply (combine _ he hhi edge).symm
    sep_apply (combine _ ha hhi parent).symm
    sep_apply (combine _ hb hhi branch).symm
    sep_run
    · exact key_ptr (n := n) (i := i) (base := g) (by assumption) (by assumption) (by omega)
    · exact key_ptr (n := n) (i := i) (base := g) (by assumption) (by assumption) (by omega)
    · exact key_ptr (n := n) (i := i) (base := g) (by assumption) (by assumption) le_rfl
    · exact ptr (n := 11*n) (fun h => by rw [h,zero_mul]) (by assumption) (by assumption)
    · exact ptr (n := n) (fun h => by rw [h,zero_mul]) (by assumption) (by assumption)
    · exact ptr (n := n) (fun h => by rw [h,zero_mul]) (by assumption) (by assumption)
    · exact ptr (n := n) (fun h => by rw [h,zero_mul]) (by assumption) (by assumption)
  · sep_run
    · exact stream_end ..
    · exact stream_end ..
    · rw [stream_end]; exact ex_eq ..
    · rw [stream_end]; exact pa_eq ..
    · rw [stream_end]; exact br_eq ..
  · exact (stream_one (levels N) n (group K inc z N)).symm
  · rw [htotal,Nat.sub_zero]
    push_cast
    nlinarith

end GraphicMI.Ram.CentroidRoots.Sweep
