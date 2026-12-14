module

public import GraphicMI.Ram.CentroidPasses
public import GraphicMI.Ram.CentroidSpace

/-! Relocatable code of the hierarchy. The root column is copied once,
so later forests can reuse the same immutable root data. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.HierarchyRAM

open LGraph TreeCuts Search Median EntryScan Dfs WordRAM WordRAM.Sep WordRAM.Std

wram_def build (copyP prepareP passesP : ℕ)
    (L,n,m,src,dst,flag,roots,e,pa,br,tmp) {
  c := L*n
  deg := tmp+n
  l := deg+n
  r := l+2*m
  b := r+2*m
  nxt := b+2*m
  g := nxt+2*m
  work := g+n+c
  z := copyP(roots,g,n)
  z := prepareP(m,src,dst,flag,tmp,l,r,b,nxt,deg)
  z := passesP(L,n,src,dst,tmp,l,r,b,nxt,deg,g,work,e,pa,br)
  return 0
}

def code (f : ℕ) : List Stmt :=
  [build (f+1) (f+2) (f+3), copy, Dfs.Lists.prepare (f+4) (f+5),
   Sweep.passes (f+6), Dfs.Lists.expand, Dfs.Lists.links, Sweep.packed (f+7),
   Sweep.one (f+8) (f+9) (f+10) (f+11),Sweep.reset,Schedule.group,Sweep.many (f+12),
   Columns.advance,Region.write (f+13) (f+14) (f+15),Dfs.visit (f+16) (f+17) (f+18),
   Median.compute (f+19) (f+20) (f+21),Columns.emit,Dfs.follow,Dfs.prepend,Dfs.eligible,
   Median.gather,Median.propagate,Median.minimum]

@[simp] theorem code_length (f : ℕ) : (code f).length = 22 := rfl

theorem deterministic (f : ℕ) : ∀ s ∈ code f, s.NoRand := by
  intro s hs
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    wram_no_rand

variable {n m N k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (inc : Columns.Inc n m) (P : TreeCuts G T)
  {S : ℕ → ℕ} {M : Program} {w f : ℕ}

set_option maxHeartbeats 1200000 in
theorem linked (h : CentroidRoots.Valid G S) (hs : ByHead K)
    (hd : Represents D K.adj inc) (hl : Indexed.Labelled G T inc)
    (hw : 11 < 2^w) (hn : 4*n*n+n < 2^w) (hc : 11*cells n N < 2^w)
    (hb : budget K.adj Finset.univ < 2^w)
    (hp : M.HasAt f (code f)) :
    Meets w M (f+3) ((Sweep.passesSpec D K inc P (table n S) N).withCost
      fun _ _ => Sweep.allCost K N) := by
  have ht : 11*n*levels N < 2^w := by rwa [Nat.mul_assoc,Nat.mul_comm n]
  have hw' : 1 < 2^w := by omega
  have hw'' : 2 < 2^w := by omega
  refine Sweep.passes_meets D K inc P N h hs hl hw ht (packedP := f+6) (hp 3 (by simp)) ?_
  intro i hi
  let key := Sweep.keys K inc (table n S) N i
  let part := (K.hierarchy P).block i
  have hh : Classes part key := Sweep.classes K inc P N i h hs hl hi
  have hd' : n+n*i < 2^w := by
    have h1 : n*(i+1) ≤ cells n N :=
      (Nat.mul_le_mul_left n hi).trans_eq (Nat.mul_comm n _)
    rw [Nat.mul_succ] at h1
    omega
  refine Sweep.packed_meets D K key inc part (n*i)
    (Sweep.good D K key inc P i hh le_rfl) hw' (oneP := f+7) (hp 6 (by simp)) ?_
  refine Sweep.one_meets D K key inc part (n*i) hw'' hn hd' hb
    (resetP := f+8) (groupP := f+9) (manyP := f+10) (advanceP := f+11)
    (hp 7 (by simp)) (hp 8 (by simp)) (hp 9 (by simp)) ?_ (hp 11 (by simp))
  refine Sweep.many_meets D K key inc (n*i) P i hh hs hw' (writeP := f+12) (hp 10 (by simp)) ?_
  intro p hf b hsz hclear
  exact Region.write_meets D _ p key inc b.a b.v b.u b.s b.z b.rows (n*i) P K
    ((K.hierarchy P).block_nonempty i p) ((K.hierarchy P).block_good i p)
    (fun x => by simpa only [hf] using hh.mem p x) hd hl
    (fun x hx => (hclear x hx).1) (fun x hx => (hclear x hx).2.1) hsz
    (fun x hx => (hclear x hx).2.2.1) (fun x hx => (hclear x hx).2.2.2)
    (visitP := f+13) (computeP := f+14) (emitP := f+15)
    (followP := f+16) (prependP := f+17) (testP := f+18)
    (gatherP := f+19) (scoreP := f+20) (minP := f+21)
    hw' hn hd' (hp 12 (by simp)) (hp 13 (by simp)) (hp 14 (by simp)) (hp 15 (by simp))
    (hp 16 (by simp)) (hp 17 (by simp)) (hp 18 (by simp)) (hp 19 (by simp))
    (hp 20 (by simp)) (hp 21 (by simp))

end GraphicMI.Ram.CentroidRoots.HierarchyRAM
