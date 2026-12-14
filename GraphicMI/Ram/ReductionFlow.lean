module

public import GraphicMI.Ram.ReductionCode
public import GraphicMI.Ram.Arena

/-! Both entry points share a single copy of the solver, the encoder and
the flow decoder. The field count is internal. The returned address is
the next free word of the arena. -/

@[expose] public section
namespace GraphicMI.Ram.Reduction
open WordRAM WordRAM.Sep MinCostFlow FlowDriver

wram_def solvePair (build run : ℕ) (src,dst,pos,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y) {
  count := build(src,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y)
  last := run(src,dst,count,pos)
  return last
}

wram_def solveSplit (build run : ℕ) (src,dst,pos,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y,r,z) {
  count := build(src,m,o,g,h,j,k,l,M,s,t,u,v,a,b,c,d,x,y,r,z)
  last := run(src,dst,count,pos)
  return last
}

def code (Q : Program) (c f : ℕ) : List Stmt :=
  [solvePair (f+2) (f+18),solveSplit (f+3) (f+18)] ++
  (reductionCode (f+2) ++ networkCode Q c (f+18))

variable {p Q : Program} {c f : ℕ}

theorem linked (hp : p.HasAt f (code Q c f)) :
    p.HasAt (f+2) (reductionCode (f+2)) ∧ p.HasAt (f+18) (networkCode Q c (f+18)) := by
  have h : p.HasAt (f+2) (reductionCode (f+2) ++ networkCode Q c (f+18)) := tail_at hp
  refine ⟨?_,tail_at h⟩
  intro i hi
  have hs := h.get (i := i) (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at hs

variable {m o g h j : ℕ}

def spec (w c : ℕ) (I : Instance) (xs params : List ℕ) (mem : Assn) : Spec (List ℕ) where
  pre ys args := ⨆ (src : ℕ) (dst : ℕ) (pos : ℕ),
    ⌜args = src :: dst :: pos :: params ∧ 15 < 2^w ∧ ys.length = I.m ∧
      src + (fields I).length*3 < 2^w ∧
      pos + I.encode.length + 2^(wordSize c I.encode + 1) + 2 ≤ 2^w⌝ *
    mem * Assn.free src ((fields I).length*3) * Assn.list dst ys * Assn.free pos (2^w-pos)
  post _ args v := ⨆ (src : ℕ) (dst : ℕ) (pos : ℕ),
    ⌜args = src :: dst :: pos :: params ∧ v = pos+I.encode.length+1+2^wordSize c I.encode⌝ *
    mem * Assn.list dst xs * Assn.free v (2^w-v)

def pairSpec (w c : ℕ) (L : SideBuffer m o g) (R : SideBuffer m h j)
    (C : CostBuffer m) (k l M : ℕ) (xs : List ℕ) :=
  spec w c (pairInstance L R C k l M) xs
    [m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t]
    (L.mem * R.mem * C.mem)

def splitSpec (w c : ℕ) (L : SideBuffer m o g) (R : SideBuffer m h j)
    (C E : CostBuffer m) (k l M : ℕ) (xs : List ℕ) :=
  spec w c (splitInstance L R C E k l M) xs
    [m,o,g,h,j,k,l,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t,E.s,E.t]
    (L.mem * R.mem * C.mem * E.mem)

variable {L : SideBuffer m o g} {R : SideBuffer m h j} {C E : CostBuffer m}
    {k l M d D N w t : ℕ} {args : List Expr} {out xs : List ℕ}

theorem pair_space :
    (fields (pairInstance L R C k l M)).length * 3 =
    rowSpace (pairNodes m o g h j) (pairLen m o g h j) := by
  rw [pairInstance,← rowSpace_length,length_pairEdges]
  rfl

theorem split_space :
    (fields (splitInstance L R C E k l M)).length * 3 =
    rowSpace (splitNodes m o g h j) (splitLen m o g h j) := by
  rw [splitInstance,← rowSpace_length,length_splitEdges]
  rfl

set_option maxHeartbeats 900000 in
theorem solvePair_meets (hp : p.HasAt f (code Q c f))
    (hh : Hosted Q c D N args (pairInstance L R C k l M) out t)
    (hx : Readback (pairInstance L R C k l M) out xs) (hd : D ≤ d)
    (hw : (scale d+1)*bits N ≤ w) (hlim : w ≤ bits N / 4000 * bits N) :
    Meets w p f ((pairSpec w c L R C k l M xs).withCost fun _ _ =>
      pairBuildTime m o g h j + t + 50) := by
  have hproc : p.procs[f]? = some (solvePair (f+2) (f+18)) := hp.head
  have hbuild := paired (w := w) (m := m) (o := o) (g := g) (h := h) (j := j) (linked hp).1
  have hrun := hh.placed_meets hd (linked hp).2 hx hw hlim
  sep_enter ys with h15 hy hs hpos
  have he := pair_space (L := L) (R := R) (C := C) (k := k) (l := l) (M := M)
  sep_apply congrArg (Assn.free src) he
  sep_step from (L,R,C)
  subst_vars
  sep_step from ys
  sep_run

set_option maxHeartbeats 900000 in
theorem solveSplit_meets (hp : p.HasAt f (code Q c f))
    (hh : Hosted Q c D N args (splitInstance L R C E k l M) out t)
    (hx : Readback (splitInstance L R C E k l M) out xs) (hd : D ≤ d)
    (hw : (scale d+1)*bits N ≤ w) (hlim : w ≤ bits N / 4000 * bits N) :
    Meets w p (f+1) ((splitSpec w c L R C E k l M xs).withCost fun _ _ =>
      splitBuildTime m o g h j + t + 50) := by
  have hproc : p.procs[f+1]? = some (solveSplit (f+3) (f+18)) :=
    hp.get (i := 1) (by simp [code])
  have hbuild := split (w := w) (m := m) (o := o) (g := g) (h := h) (j := j) (linked hp).1
  have hrun := hh.placed_meets hd (linked hp).2 hx hw hlim
  sep_enter ys with h15 hy hs hpos
  have he := split_space (L := L) (R := R) (C := C) (E := E) (k := k) (l := l) (M := M)
  sep_apply congrArg (Assn.free src) he
  sep_step from (L,R,C,E)
  subst_vars
  sep_step from ys
  sep_run

end GraphicMI.Ram.Reduction
