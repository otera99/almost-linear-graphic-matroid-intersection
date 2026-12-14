module

public import GraphicMI.Ram.PriceReadout
public import WordRAM.Module

/-!
# One linked RAM program for the transshipment and both price columns

The input contains the regular network table and three redundant columns
for scanning the support. Only the solver writes the flow column.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceDriver
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow Difference

wram_def main (go scanP emitP computeP : ℕ) (len) {
  m := mem[len-1]
  bound := mem[len-2]
  k := mem[len-3]
  n := mem[len-4]
  r := mem[len-5]
  lim := mem[len-6]
  o := mem[len-7]
  h := mem[len-8]
  d := m+m+m
  a := d+n
  b := a+2*n
  u := b+n
  v := u+r
  q := v+r
  f := q+r
  x := go(f+r,f,h,len)
  z := scanP(a,b,n,r,lim,u,v,q,f)
  z := emitP(a,b,n,lim,o,d)
  s := mem[d+k]
  z := computeP(m,bound,s,0,m,d)
  return d
}

def front : List Stmt :=
  [main 1 11 12 17,runNetwork 2 18 9,encodeInstance 3 4 6,countBits 4,log2 5,bitLength,
    emitAll 7,writeField 8,writeInt,readFlow 10,readNat, Arcs.scan 13 14,emit 15,start 16,
    merge 15,find,ufInit,PriceColumns.compute]

def prog (Q : Program) (c : ℕ) : Program := ⟨front ++ runner Q c 18⟩

theorem linked (Q : Program) (c : ℕ) : (prog Q c).HasAt 18 (runner Q c 18) := by
  exact Program.hasAt_append_right (l₁ := front) (Program.hasAt_self _)

variable {n m p : ℕ} (N : ℕ) (I : Instance) (G : Arcs n p)
  (o : Fin n) (U B : ℕ) (a idx : Fin m → ℕ) (S : Finset (Fin m)) (k : Fin n)

def input :=
  List.ofFn a ++ List.ofFn idx ++ Restrict.bitmap S ++ List.replicate n 0 ++
    List.replicate (2*n) 0 ++ List.replicate n 0 ++ G.fromCells ++ G.toCells ++
    List.ofFn G.cost ++ List.replicate p 0 ++ Field.rows (fields I) ++
    [N,(fields I).length,o.val,U,p,n,k.val,B,m]

@[simp] theorem input_length :
    (input N I G o U B a idx S k).length =
      m+m+m+n+2*n+n+p+p+p+p+(fields I).length*3+9 := by
  simp only [input,List.length_append,List.length_ofFn,Restrict.bitmap_length,
    Arcs.from_length,Arcs.to_length,List.length_replicate,Field.rows_length]
  rfl

theorem split_input (w : ℕ) :
    let xs := input N I G o U B a idx S k
    let d := m+m+m
    let u := d+n+2*n+n
    Assn.list 0 (xs ++ List.replicate (2^w-xs.length) 0) =
      Assn.list 0 (List.ofFn a) * Assn.list m (List.ofFn idx) *
      Assn.list (m+m) (Restrict.bitmap S) * Assn.list d (List.replicate n 0) *
      Assn.list (d+n) (List.replicate (2*n) 0) * Assn.list (d+n+2*n) (List.replicate n 0) *
      Assn.list u G.fromCells * Assn.list (u+p) G.toCells *
      Assn.list (u+p+p) (List.ofFn G.cost) * Assn.list (u+p+p+p) (List.replicate p 0) *
      Assn.list (u+p+p+p+p) (Field.rows (fields I)) * Assn.list (xs.length-9) [N] *
      Assn.list (xs.length-8) [(fields I).length] * Assn.list (xs.length-7) [o.val] *
      Assn.list (xs.length-6) [U] * Assn.list (xs.length-5) [p] *
      Assn.list (xs.length-4) [n] * Assn.list (xs.length-3) [k.val] *
      Assn.list (xs.length-2) [B] * Assn.list (xs.length-1) [m] *
      Assn.free xs.length (2^w-xs.length) := by
  dsimp only
  rw [Assn.list_append,zero_add,Assn.free]
  rw [input_length]
  simp only [input,Assn.list_append,zero_add,List.length_append,List.length_ofFn,
    Restrict.bitmap_length,Arcs.from_length,Arcs.to_length,List.length_replicate,
    Field.rows_length,Assn.list_cons,Assn.list_nil,mul_one,mul_assoc]
  rfl

variable {N I} {Q : Program} {c D time w : ℕ} {args : List Expr} {out : List ℕ}

set_option maxHeartbeats 2500000 in
theorem main_meets (L : Labels) (dist : Fin n → ℕ)
    (host : Hosted Q c D N args I out time) (hx : Readback I out (List.ofFn G.flow))
    (hw : w ≤ bits N / 4000 * bits N)
    (hu : I.maxCapacity < 2^w) (hk : 2^I.limbWidth < 2^w)
    (hr : (input N I G o L.U B a idx S k).length + I.encode.length +
      2^(wordSize c I.encode + 1) + 2 ≤ 2^w)
    (hU : 4*L.U < 2^w) (ha : ∀ i, B+a i < 2^w) (hj : ∀ i, idx i < n+2)
    (ht : G.Tight L) (hre : G.Reaches o) (ho : L.D o = 0)
    (hd : values L n = List.ofFn dist) :
    let xs := input N I G o L.U B a idx S k
    Meets w (prog Q c) 0 (inputSpec xs (2^w-xs.length) (PriceColumns.result B a idx S dist k)
      (time + Arcs.budget n p + 80*m + 300)) := by
  have hp : (prog Q c).procs[0]? = some (main 1 11 12 17) := rfl
  have hgo := host.runNetwork_meets hx hw hu hk (p := prog Q c) (f := 1) (en := 2) (rd := 9)
    (cnt := 3) (lg := 4) (bl := 5) (emit := 6) (one := 7) (wr := 8) (r := 10)
    rfl rfl rfl rfl rfl rfl rfl rfl (linked Q c) rfl rfl
  have hlen := input_length N I G o L.U B a idx S k
  have hsize : p = I.m := by simpa using hx.2.1
  have hpos : 1 ≤ 2^wordSize c I.encode := Nat.one_le_two_pow
  have hfit : (input N I G o L.U B a idx S k).length < 2^w := by omega
  have hscan := G.scan_meets L (w := w) (p := prog Q c) (f := 11) (startP := 13)
    (mergeP := 14) (initP := 16) (findP := 15) (by omega) hU ht rfl rfl rfl rfl rfl
  have hcol := PriceColumns.compute_meets B (dist k) a idx dist (w := w)
    (p := prog Q c) (f := 17) (by omega) ha hj rfl
  have hres := PriceColumns.result_length B a idx S dist k
  have hy := List.length_replicate (n := p) (a := (0:ℕ))
  have hdist : (List.ofFn dist).length = n := List.length_ofFn
  sep_enter
  sep_apply split_input N I G o L.U B a idx S k w
  simp only [Assn.list_singleton]
  iterate 15 sep_step
  subst h d b v f
  sep_step from (List.replicate p 0)
  sep_step from ()
  sep_apply G.state_eq L p (m+m+m+n) (m+m+m+n+2*n)
  have hlinked : G.Linked p S_1 := by assumption
  have hemit := emit_meets L o S_1 (w := w) (p := prog Q c) (f := 12) (findP := 15)
    (by omega) hU ho (hre S_1 hlinked) rfl rfl
  sep_step from ()
  sep_apply congrArg (Assn.list (m+m+m)) hd
  sep_step
  obtain rfl : s = dist k := hs.trans (by simp)
  sep_step from ()
  sep_apply (PriceColumns.split_output B a idx S dist k).symm
  sep_run
  unfold Arcs.budget
  omega

end GraphicMI.Ram.PriceDriver
