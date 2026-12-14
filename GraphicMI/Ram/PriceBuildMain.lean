module

public import GraphicMI.Ram.PriceBuildLayout
public import GraphicMI.Ram.PriceBuildData

/-!
# A relocatable assembler of the complete price-driver input

The supplied addresses point to the two sides of the last centroid
network, the sign and magnitude arrays of the original negated profit,
and the unmodified last flow column. Both output regions start zeroed.
-/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep

wram_def assemble (originalP layoutP : ℕ)
    (buf,src,flow,m,o,g,h,j,N,B,s,t,u,v,a,b,c,d,x,y) {
  stop := originalP(src,m,o,g,h,j,N,s,t,u,v,a,b,c,d,x,y)
  n := (1+(m+(o+(g+g))))+(1+(m+(h+(j+j))))
  last := layoutP(buf,src,flow,x,y,n,(stop-src)/15,m,N,B)
  return last
}

def code (f : ℕ) :=
  [assemble (f+1) (f+2), originalArcs (f+10+6) (f+10+7), layout (f+3) (f+6),
   surface (f+4) (f+5), make (f+7) (f+10+8) (f+9), flatten, writeLabels,
   orient (f+8), one (f+10+9), writeBills] ++ reductionCode (f+10)

variable {m o g h j n p : ℕ} (L : SideBuffer m o g) (R : SideBuffer m h j)
    (z : ℕ × ℕ) (N B : ℕ) (a : Fin m → ℤ)

def mainSpec (w : ℕ) (xs ys : List ℕ) : Spec Unit where
  pre _ args := ⨆ (buf : ℕ) (src : ℕ) (flow : ℕ),
    ⌜args = [buf,src,flow,m,o,g,h,j,N,B,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,z.1,z.2] ∧
      15 < 2^w ∧ N+1 < 2^w ∧ N*B < 2^w ∧ src+pairLen m o g h j*15 < 2^w ∧
      buf+packSize m (pairNodes m o g h j) (pairLen m o g h j) < 2^w⌝ *
    L.mem * R.mem * (negCosts a z).mem * Assn.list flow xs *
    Assn.free src (pairLen m o g h j*15) *
    Assn.free buf (packSize m (pairNodes m o g h j) (pairLen m o g h j))
  post _ args r := ⨆ (buf : ℕ) (src : ℕ) (flow : ℕ),
    ⌜args = [buf,src,flow,m,o,g,h,j,N,B,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,z.1,z.2] ∧
      r = buf+ys.length⌝ *
    L.mem * R.mem * (negCosts a z).mem * Assn.list flow xs * Assn.list buf ys

def mainCost (m n p : ℕ) := 150*p + layoutCost m n p + 1100

variable {w f : ℕ} {prog : Program} (hp : prog.HasAt f (code f))
    (E : Rows p) (x : Fin p → ℕ) (V : Rows (p+p+n)) (F : Finset (Fin m))

include hp in
theorem layout_linked (hv : V.edges = augmentedEdges E x n)
    (hb : ∀ i, N*B+(V.cost i).natAbs < 2^w) (ha : ∀ i, B+(a i).natAbs < 2^w)
    (hx : Chosen x F) :
    Meets w prog (f+2) ((layoutSpec E x V N B a F w).withCost fun _ _ => layoutCost m n p) := by
  have hr : prog.HasAt (f+10) (reductionCode (f+10)) := tail_at hp
  apply layout_meets (build := f+3) (labelP := f+6)
  · exact hp.get (i := 2) (by simp [code])
  · refine surface_meets E x V (makeP := f+4) (flattenP := f+5) ?_ ?_ ?_ hv hb
    · exact hp.get (i := 3) (by simp [code])
    · apply make_meets (orientP := f+7) (plainP := f+10+8) (billsP := f+9)
        (oneP := f+8) (wr := f+10+9)
      · exact hp.get (i := 4) (by simp [code])
      · exact hp.get (i := 7) (by simp [code])
      · exact hr.get (i := 8) (by simp [reductionCode])
      · exact hp.get (i := 9) (by simp [code])
      · exact hp.get (i := 8) (by simp [code])
      · exact hr.get (i := 9) (by simp [reductionCode])
    · exact hp.get (i := 5) (by simp [code])
  · exact labels_meets B a x F (hp.get (i := 6) (by simp [code])) ha hx

set_option maxHeartbeats 1900000 in
include hp in
theorem assemble_meets (he : E.edges = original L R (negCosts a z) N)
    (hn : n = pairNodes m o g h j) (hv : V.edges = augmentedEdges E x n)
    (hb : ∀ i, N*B+(V.cost i).natAbs < 2^w) (ha : ∀ i, B+(a i).natAbs < 2^w)
    (hx : Chosen x F) :
    Meets w prog f ((mainSpec L R z N B a w (List.ofFn x) (packed E x V N B a F)).withCost
      fun _ _ => mainCost m n p) := by
  have hproc : prog.procs[f]? = some (assemble (f+1) (f+2)) := hp.head
  have hr : prog.HasAt (f+10) (reductionCode (f+10)) := tail_at hp
  have ho := original_meets (m := m) (o := o) (g := g) (h := h) (j := j) (w := w)
    (f := f+1) (hp.get (i := 1) (by simp [code])) hr
  have hl := layout_linked N B a hp E x V F hv hb ha hx
  have hm : p = pairLen m o g h j := by
    simpa only [Rows.length_edges,original_length] using congrArg List.length he
  have hsize := packed_length E x V N B a F
  sep_enter ghost with h15 hN hNB hsrc hbuf
  have hc := hbuf
  unfold packSize scratch at hc
  sep_step from (L,R,negCosts a z)
  subst_vars
  sep_apply congrArg (Assn.list src) (congrArg arcListWords he.symm)
  sep_apply CostBuffer.mem.eq_def (negCosts a z)
  have hnodes : 1+(m+(o+(g+g)))+(1+(m+(h+(j+j)))) = pairNodes m o g h j := rfl
  sep_step
  sep_step from ()
  sep_apply (CostBuffer.mem.eq_def (negCosts a z)).symm
  unfold mainCost
  sep_run

end GraphicMI.Ram.PriceBuild
