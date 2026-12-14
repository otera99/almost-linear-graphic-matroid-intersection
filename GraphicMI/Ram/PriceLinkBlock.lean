module

public import GraphicMI.Ram.PriceLinkReceipt

/-! Consume the exact heap produced by the last ordinary pair solve.
Gate counts are read from its two-word record. No final exchange is
required, so the routing columns remain available. -/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep MinCostFlow CentroidRoots FlowDriver

wram_def finish (build price : ℕ)
    (m,n,r,H,o,h,N,B,x,y,info,s,t,flow,src,buf,pos) {
  g := mem[info]
  q := mem[info+1]
  left := x+m+m+m+m+m+H*n
  right := y+m+m+m+m+m+H*r
  stop := build(buf,src,flow,m,o,g,h,q,N,B,x+m,x+m+m,left,left+H*n,
    y+m,y+m+m,right,right+H*r,s,t)
  z := price(buf,stop-buf,pos)
  return z
}

def block (Q : Program) (c f : ℕ) :=
  [finish (f+1) (f+27)] ++ (PriceBuild.code (f+1) ++ code Q c (f+27))

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {U T : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    (a : Fin m → ℤ) (z : ℕ × ℕ) (B : ℕ)

def rawSize := pairLen m L.o L.g R.o R.g * 15
def payloadSpace := PriceBuild.packSize m (pairNodes m L.o L.g R.o R.g) (pairLen m L.o L.g R.o R.g)

def finishSpec (I : Instance) (c W : ℕ) (xs ys : List ℕ) : Spec Unit where
  pre _ args := ⨆ (x : ℕ) (y : ℕ) (info : ℕ) (flow : ℕ) (src : ℕ) (buf : ℕ) (pos : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,B,x,y,info,z.1,z.2,flow,src,buf,pos] ∧
      x+Wire.space m (cells n N) < 2^W ∧ y+Wire.space m (cells r N) < 2^W ∧
      src+rawSize L R < 2^W ∧ buf+payloadSpace L R < 2^W ∧ room I c pos W⌝ *
    Wire.produced L x * Wire.produced R y * (info ↦ L.g) * (info+1 ↦ R.g) *
    (negCosts a z).mem * Assn.list flow xs * Assn.free src (rawSize L R) *
    Assn.free buf (payloadSpace L R) * Assn.free pos (2^W-pos)
  post _ args v := ⨆ (x : ℕ) (y : ℕ) (info : ℕ) (flow : ℕ) (src : ℕ) (buf : ℕ) (pos : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,B,x,y,info,z.1,z.2,flow,src,buf,pos] ∧
      v = next I c pos⌝ *
    Wire.produced L x * Wire.produced R y * (info ↦ L.g) * (info+1 ↦ R.g) *
    (negCosts a z).mem * Assn.list flow xs * Assn.list buf ys * Assn.free v (2^W-v)

def finishCost (m t s : ℕ) := t+801*s+80*m+490

variable {prog Q : Program} {f c D W t s : ℕ} {I : Instance} {xs ys out : List ℕ}

set_option maxHeartbeats 2000000 in
theorem finish_meets (hp : prog.HasAt f (block Q c f))
    (hw : (scale D+1)*Ram.bits N ≤ W) (hlim : W ≤ Ram.bits N / 4000 * Ram.bits N)
    (h15 : 15 < 2^W) (hN : N+1 < 2^W) (hU : 4*(N*B) < 2^W) (hB : 3*B < 2^W)
    (hbuild : ∀ p q, Meets W prog (f+1)
      ((PriceBuild.mainSpec (L.buffer p) (R.buffer q) z N B a W xs ys).withCost fun _ _ => t))
    (hprice : Delivers Q c D N B m I ys out s) (hlen : ys.length = payloadSpace L R) :
    Meets W prog f ((finishSpec L R a z B I c W xs out).withCost fun _ _ => finishCost m t s) := by
  have hproc : prog.procs[f]? = some (finish (f+1) (f+27)) := hp.head
  have hlink : prog.HasAt (f+1) (PriceBuild.code (f+1) ++ code Q c (f+27)) := tail_at hp
  have hsolver : prog.HasAt (f+27) (code Q c (f+27)) := tail_at hlink
  have hgo := hprice.2 hsolver hw hlim hU hB
  sep_enter ghost with hx hy hsrc hbuf hpos
  have hleft := hx
  have hright := hy
  rw [Wire.space_eq] at hleft hright
  have hn : levels N * n = cells n N := rfl
  have hr : levels N * r = cells r N := rfl
  have hmake := hbuild (Wire.addr x m (cells n N)) (Wire.addr y m (cells r N))
  simp only [payloadSpace,rawSize] at hbuf hsrc hlen ⊢
  iterate 4 sep_step
  subst_vars
  sep_apply Wire.produced.eq_def L x
  sep_apply Wire.produced.eq_def R y
  sep_step from ()
  sep_apply (Wire.produced.eq_def L x).symm
  sep_apply (Wire.produced.eq_def R y).symm
  sep_step from ()
  unfold finishCost
  sep_run

end GraphicMI.Ram.PriceLink
