module

public import GraphicMI.Ram.PriceBuildOrdinary
public import GraphicMI.Ram.AssembledTrial

/-! A relocatable version of the price driver. Return the new arena
frontier, and overwrite the first three columns with the payload. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow Difference FlowDriver

wram_def driver (go scanP emitP computeP : ℕ) (buf,len,pos) {
  endPos := buf+len
  m := mem[endPos-1]
  bound := mem[endPos-2]
  k := mem[endPos-3]
  n := mem[endPos-4]
  r := mem[endPos-5]
  lim := mem[endPos-6]
  o := mem[endPos-7]
  h := mem[endPos-8]
  d := buf+m+m+m
  a := d+n
  b := a+2*n
  u := b+n
  v := u+r
  q := v+r
  f := q+r
  last := go(f+r,f,h,pos)
  z := scanP(a,b,n,r,lim,u,v,q,f)
  z := emitP(a,b,n,lim,o,d)
  s := mem[d+k]
  z := computeP(m,bound,s,buf,buf+m,d)
  return last
}

def code (Q : Program) (c f : ℕ) :=
  [driver (f+8) (f+1) (f+2) (f+7),Arcs.scan (f+3) (f+4),emit (f+5),
    start (f+6),merge (f+5),find,ufInit,PriceColumns.compute] ++ networkCode Q c (f+8)

def room (I : Instance) (c pos W : ℕ) :=
  pos+I.encode.length+2^(wordSize c I.encode+1)+2 ≤ 2^W

def next (I : Instance) (c pos : ℕ) := pos+I.encode.length+1+2^wordSize c I.encode

def spec (I : Instance) (c W : ℕ) (xs ys : List ℕ) : Spec Unit where
  pre _ args := ⨆ (buf : ℕ) (pos : ℕ),
    ⌜args = [buf,xs.length,pos] ∧ buf+xs.length < 2^W ∧ room I c pos W⌝ *
    Assn.list buf xs * Assn.free pos (2^W-pos)
  post _ args r := ⨆ (buf : ℕ) (pos : ℕ),
    ⌜args = [buf,xs.length,pos] ∧ r = next I c pos⌝ *
    Assn.list buf ys * Assn.free r (2^W-r)

variable {n m p : ℕ} (N : ℕ) (I : Instance) (G : Arcs n p)
  (o : Fin n) (U B : ℕ) (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin n)

theorem open_input (buf : ℕ) :
    let xs := PriceDriver.input N I G o U B a idx S k
    let d := buf+m+m+m
    let u := d+n+2*n+n
    let t := buf+xs.length
    Assn.list buf xs =
      Assn.list buf (List.ofFn a) * Assn.list (buf+m) (List.ofFn idx) *
      Assn.list (buf+m+m) (Restrict.bitmap S) * Assn.list d (List.replicate n 0) *
      Assn.list (d+n) (List.replicate (2*n) 0) * Assn.list (d+n+2*n) (List.replicate n 0) *
      Assn.list u G.fromCells * Assn.list (u+p) G.toCells *
      Assn.list (u+p+p) (List.ofFn G.cost) * Assn.list (u+p+p+p) (List.replicate p 0) *
      Assn.list (u+p+p+p+p) (Field.rows (fields I)) * (t-9 ↦ N) *
      (t-8 ↦ (fields I).length) * (t-7 ↦ o.val) * (t-6 ↦ U) * (t-5 ↦ p) *
      (t-4 ↦ n) * (t-3 ↦ k.val) * (t-2 ↦ B) * (t-1 ↦ m) := by
  dsimp only
  rw [PriceDriver.input_length]
  simp only [PriceDriver.input,Assn.list_append,List.length_append,List.length_ofFn,
    Restrict.bitmap_length,Arcs.from_length,Arcs.to_length,List.length_replicate,
    Field.rows_length,Assn.list_cons,Assn.list_nil,mul_one,mul_assoc,← Nat.add_assoc]
  rfl

theorem close_output (buf : ℕ) (dist : Fin n → ℕ) :
    Assn.list buf (List.ofFn (PriceColumns.left B (dist k) a idx dist)) *
    Assn.list (buf+m) (List.ofFn (PriceColumns.right B (dist k) a idx dist)) *
    Assn.list (buf+m+m) (Restrict.bitmap S) =
      Assn.list buf (PriceColumns.result B a idx S dist k) := by
  simp only [PriceColumns.result,Assn.list_append,List.length_append,List.length_ofFn,
    ← Nat.add_assoc]

variable {N I} {Q prog : Program} {f c D d time W : ℕ} {out : List ℕ}

def cost (time m n p : ℕ) := time + Arcs.budget n p + 80*m + 330

set_option maxHeartbeats 2500000 in
theorem driver_meets (L : Labels) (dist : Fin n → ℕ)
    (hp : prog.HasAt f (code Q c f))
    (host : Hosted Q c D N [] I out time) (hx : Readback I out (List.ofFn G.flow))
    (hd : D ≤ d) (hw : (scale d+1)*bits N ≤ W) (hlim : W ≤ bits N / 4000 * bits N)
    (hU : 4*L.U < 2^W) (ha : ∀ i, B+a i < 2^W) (hj : ∀ i, idx i < n+2)
    (ht : G.Tight L) (hre : G.Reaches o) (ho : L.D o = 0)
    (hv : values L n = List.ofFn dist) :
    Meets W prog f ((spec I c W (PriceDriver.input N I G o L.U B a idx S k)
      (PriceColumns.result B a idx S dist k)).withCost fun _ _ => cost time m n p) := by
  have hproc : prog.procs[f]? = some (driver (f+8) (f+1) (f+2) (f+7)) := hp.head
  have hnet : prog.HasAt (f+8) (networkCode Q c (f+8)) := tail_at hp
  have hgo := host.placed_meets hd hnet hx hw hlim
  have hlen := PriceDriver.input_length N I G o L.U B a idx S k
  have hy : (List.replicate p 0).length = I.m := by simpa using hx.2.1
  have hdist : (List.ofFn dist).length = n := List.length_ofFn
  sep_enter ghost with hfit hroom
  unfold room at hroom
  have hscan := G.scan_meets L (w := W) (p := prog) (f := f+1) (startP := f+3)
    (mergeP := f+4) (initP := f+6) (findP := f+5) (by omega) hU ht
    (hp.get (i := 1) (by simp [code])) (hp.get (i := 3) (by simp [code]))
    (hp.get (i := 6) (by simp [code])) (hp.get (i := 4) (by simp [code]))
    (hp.get (i := 5) (by simp [code]))
  have hcol := PriceColumns.compute_meets B (dist k) a idx dist (w := W)
    (p := prog) (f := f+7) (by omega) ha hj (hp.get (i := 7) (by simp [code]))
  sep_apply open_input N I G o L.U B a idx S k buf
  sep_step
  subst endPos
  iterate 15 sep_step
  subst_vars
  sep_step from (List.replicate p 0)
  sep_step from ()
  sep_apply G.state_eq L p (buf+m+m+m+n) (buf+m+m+m+n+2*n)
  have hlinked : G.Linked p S_1 := by assumption
  have hemit := emit_meets L o S_1 (w := W) (p := prog) (f := f+2) (findP := f+5)
    (by omega) hU ho (hre S_1 hlinked)
    (hp.get (i := 2) (by simp [code])) (hp.get (i := 5) (by simp [code]))
  sep_step from ()
  sep_apply congrArg (Assn.list (buf+m+m+m)) hv
  sep_step
  obtain rfl : s = dist k := hs.trans (by simp)
  sep_step from ()
  sep_apply close_output B a idx S k buf dist
  unfold cost Arcs.budget
  sep_run

end GraphicMI.Ram.PriceLink
