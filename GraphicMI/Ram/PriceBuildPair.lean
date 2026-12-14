module

public import GraphicMI.Ram.PriceBuildTable

/-! Restore the original costs and raise only the return capacity. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep CentroidRoots

variable {m o g h j : ℕ}

def original (L : SideBuffer m o g) (R : SideBuffer m h j) (C : CostBuffer m) (M : ℕ) :=
  doubleRows L R 1 1 M 0 true ++ C.lastRows 1 (sideSize m o g) 0 (M+1)

theorem original_length (L : SideBuffer m o g) (R : SideBuffer m h j)
    (C : CostBuffer m) (M : ℕ) :
    (original L R C M).length = pairLen m o g h j := by
  rw [original,List.length_append,double_length,CostBuffer.lastLen]
  rfl

wram_def originalArcs (both finish : ℕ) (dst,m,o,g,h,j,M,s,t,u,v,a,b,c,d,x,y) {
  dst := both(dst,0,1,m,o,g,h,j,1,1,M,s,t,u,v,a,b,c,d)
  dst := finish(dst,m,1,1+(m+(o+(g+g))),x,y,0,M+1)
  return dst
}

def originalSpec (w m o g h j : ℕ) :
    Spec (SideBuffer m o g × SideBuffer m h j × CostBuffer m) where
  pre := fun (L,R,C) args => ⨆ (dst : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t] ∧
      dst+pairLen m o g h j*15 < 2^w ∧ pairNodes m o g h j < 2^w ∧ M+1 < 2^w⌝ *
    L.mem * R.mem * C.mem * Assn.free dst (pairLen m o g h j*15)
  post := fun (L,R,C) args r => ⨆ (dst : ℕ) (M : ℕ),
    ⌜args = [dst,m,o,g,h,j,M,L.s,L.t,L.u,L.v,R.s,R.t,R.u,R.v,C.s,C.t] ∧
      r = dst+pairLen m o g h j*15⌝ *
    L.mem * R.mem * C.mem * Assn.list dst (arcListWords (original L R C M))

theorem original_meets {p : Program} {w f b : ℕ}
    (hp : p.procs[f]? = some (originalArcs (b+6) (b+7))) (hb : p.HasAt b (reductionCode b)) :
    Meets w p f ((originalSpec w m o g h j).withCost fun _ _ => 150*pairLen m o g h j+920) := by
  have hd := Reduction.both (m := m) (o := o) (g := g) (h := h) (j := j) (w := w) hb
  have hl := lastArcs_meets (m := m) (w := w) (f := b+7) (labels := b+10) (wr := b+9)
    (hb.get (i := 7) (by simp [reductionCode])) (hb.get (i := 10) (by simp [reductionCode]))
    (hb.get (i := 9) (by simp [reductionCode]))
  sep_enter ⟨L,R,C⟩ with hdst hw hM
  have hr : true.toNat = 1 := rfl
  have hsr : 1+m ≤ sideSize m h j := by unfold sideSize; omega
  unfold pairNodes at hw
  unfold pairLen at hdst ⊢
  sep_apply split_arcs dst (doubleLen m o g h j) (m+1)
  sep_step from (true,L,R)
  have hsize : 1+(m+(o+(g+g))) = sideSize m o g := rfl
  sep_step from C
  have hj := join_arcs dst (doubleRows L R 1 1 M 0 true) (C.lastRows 1 (sideSize m o g) 0 (M+1))
  rw [double_length] at hj
  sep_apply hj
  sep_run
  unfold pairLen
  omega

variable {n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {T U : Finset (Fin m)} (L : Side G T N) (R : Side H U N) (a : Fin m → ℤ)

theorem original_eq (p q : SideAddr) (z : ℕ × ℕ) :
    let Z := L.pair R
    (rows Z.order (PriceOrder.restored Z a)).edges =
      original (L.buffer p) (R.buffer q) (negCosts a z) N := by
  have he := CodeOrder.pair_rows (Equiv.refl _) L.order R.order
    (L.shape.gates.network 1 N) (R.shape.gates.network 1 N) (N+1) a
  rw [L.sections,R.sections] at he
  intro Z
  rw [rows_eq]
  apply he.trans
  simp only [original,doubleRows,Side.buffer,negCosts,CostBuffer.lastRows,CostBuffer.labels,
    Wiring.rows,zero_add,List.append_assoc]
  rfl

theorem count_eq :
    (L.pair R).order.m = pairLen m L.o L.g R.o R.g := by
  have h := congrArg List.length (original_eq L R (fun _ => 0) ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ (0,0))
  simpa only [Rows.length_edges,original_length] using h

theorem nodes_eq : (L.pair R).order.n = pairNodes m L.o L.g R.o R.g := rfl

theorem locations_eq :
    let Z := L.pair R
    PriceOrder.locations (Z.L.shape.gates.network 1 N) Z.order.price.nodes =
      fun i : Fin m => 1+i.val+2 := rfl

theorem origin_eq :
    let Z := L.pair R
    (PriceOrder.origin (Z.L.shape.gates.network 1 N) Z.order.price.nodes).val = 0 := rfl

end GraphicMI.Ram.PriceBuild
