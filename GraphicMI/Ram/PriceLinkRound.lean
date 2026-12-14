module

public import GraphicMI.Ram.PriceLinkLast

/-!
# The last ordinary call, from two sparse matrices to signed prices

This replaces the final exchange. It uses the same perturbed pair
instance, the same flow vector, and the two gate arrays just written.
The buffers holding the original weights and the perturbed weights
are different. Two consecutive arena slots suffice for the solvers.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots MinCostFlow FlowDriver Reduction

wram_def finalPair (assembleP finishP : ℕ)
    (m,n,r,H,o,h,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,s,t,buf,dst,pos,info,B,a,b,src,out) {
  endPos := assembleP(m,n,r,H,o,h,1,1,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,s,t,buf,dst,pos,info)
  last := finishP(m,n,r,H,o,h,N,B,x,y,info,a,b,dst,src,out,endPos)
  return last
}

variable {n r m N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N)
    (C : CostBuffer m) (a : Fin m → ℤ) (z : ℕ × ℕ) (B : ℕ)

def finalSpec (I : Instance) (c c' W : ℕ) (xs ys : List ℕ) : Spec Unit where
  pre _ args := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ) (src : ℕ) (out : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,
      C.s,C.t,buf,dst,pos,info,B,z.1,z.2,src,out] ∧
      x+Wire.space m (cells n N) < 2^W ∧ y+Wire.space m (cells r N) < 2^W ∧
      buf+(fields (pairData L R C 1 1 x y)).length*3 < 2^W ∧
      room (pairData L R C 1 1 x y) c pos W ∧
      room I c' (next (pairData L R C 1 1 x y) c pos) W ∧
      src+rawSize L R < 2^W ∧ out+payloadSpace L R < 2^W⌝ *
    Wire.source L i j1 f1 * Wire.source R i2 j2 f2 *
    Wire.sparse L e1 p1 b1 * Wire.sparse R e2 p2 b2 *
    Assn.free x (Wire.space m (cells n N)) * Assn.free y (Wire.space m (cells r N)) *
    C.mem * (info ↦ 0) * (info+1 ↦ 0) *
    Assn.free buf ((fields (pairData L R C 1 1 x y)).length*3) *
    Assn.list dst (List.replicate (pairData L R C 1 1 x y).m 0) * Assn.free pos (2^W-pos) *
    (negCosts a z).mem * Assn.free src (rawSize L R) * Assn.free out (payloadSpace L R)
  post _ args v := ⨆ (i : ℕ) (j1 : ℕ) (f1 : ℕ) (e1 : ℕ) (p1 : ℕ) (b1 : ℕ) (x : ℕ)
      (i2 : ℕ) (j2 : ℕ) (f2 : ℕ) (e2 : ℕ) (p2 : ℕ) (b2 : ℕ) (y : ℕ)
      (buf : ℕ) (dst : ℕ) (pos : ℕ) (info : ℕ) (src : ℕ) (out : ℕ),
    ⌜args = [m,n,r,levels N,L.o,R.o,N,i,j1,f1,e1,p1,b1,x,i2,j2,f2,e2,p2,b2,y,
      C.s,C.t,buf,dst,pos,info,B,z.1,z.2,src,out] ∧
      v = next I c' (next (pairData L R C 1 1 x y) c pos)⌝ *
    Wire.source L i j1 f1 * Wire.source R i2 j2 f2 *
    Wire.produced L x * Wire.produced R y * C.mem * (info ↦ L.g) * (info+1 ↦ R.g) *
    Assn.list dst xs * (negCosts a z).mem * Assn.list out ys * Assn.free v (2^W-v)

def lastCost (m t s : ℕ) := 900*(t/1001) + finishCost m t s + 200

variable {p Q Q' : Program} {W f c c' t s D D' : ℕ} {I : Instance}

set_option maxHeartbeats 2600000 in
theorem final_meets {pair price : ℕ} {xs ys : List ℕ}
    (hw : 15 < 2^W) (hp : p.procs[f]? = some (finalPair pair price))
    (ha : Meets W p pair ((assembledPairSpec L R C 1 1 W c xs).withCost fun _ _ => 900*(t/1001)))
    (hb : Meets W p price ((finishSpec L R a z B I c' W xs ys).withCost
      fun _ _ => finishCost m t s)) :
    Meets W p f ((finalSpec L R C a z B I c c' W xs ys).withCost fun _ _ => lastCost m t s) := by
  sep_enter ghost with hx hy hbuf hr₁ hr₂ hsrc hout
  unfold room at hr₁
  sep_step from ()
  subst_vars
  sep_step from ()
  unfold lastCost
  sep_run
  exact hlast

def lastCode (Q Q' : Program) (c c' f : ℕ) :=
  let pos := f+1+(assembly Q c (f+1)).length
  [finalPair (f+1) pos] ++ (assembly Q c (f+1) ++ block Q' c' pos)

set_option synthInstance.maxSize 8192 in
theorem Final.linked {cert : Certified (Fin m)} {w : Fin m → ℤ}
    (h : Final L R a w Q Q' c D c' D' B cert t s)
    (hp : p.HasAt f (lastCode Q Q' c c' f))
    (hw : Room N m W) (hn : n ≤ 2*m) (hr : r ≤ 2*m)
    (hlo : (scale D+1)*Ram.bits N ≤ W) (hlo' : (scale D'+1)*Ram.bits N ≤ W)
    (hlim : W ≤ Ram.bits N / 4000 * Ram.bits N)
    (hN : N+1 < 2^W) (hU : 4*(N*B) < 2^W) (hB : 3*B < 2^W)
    (q : ℕ × ℕ) :
    let Z := L.pair R
    let xs := values Z.order (Z.net 1 1 w) Q c D N
    let ys := SplitCheck.payload (Equiv.refl _) B cert
    Meets W p f ((finalSpec L R (negCosts w q) a z B (finalInstance L R a w Q c D)
      c c' W xs ys).withCost fun _ _ => lastCost m t s) := by
  let pos := f+1+(assembly Q c (f+1)).length
  have h₁ : p.HasAt (f+1) (assembly Q c (f+1) ++ block Q' c' pos) := tail_at hp
  exact final_meets L R (negCosts w q) a z B hw.wide
    (show p.procs[f]? = some (finalPair (f+1) pos) from hp.head)
    (h.2.1.assembled (head_at h₁) hw hn hr hlo hlim q)
    (h.finish L R a w (tail_at h₁) hlo' hlim hw.wide hN hU hB z)

end GraphicMI.Ram.PriceLink
