module

public import GraphicMI.Ram.FreshInspect

/-! # A leaf call tests the rank and writes one color descriptor -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph
open scoped ENNReal

variable {V E : Type*} {G : LGraph V E} {N b A k mp x base dst j : ℕ}
    (C : Machine N b A) (D : Local G N) (name : E → ℕ)
    {σ : Bits} {T : ℝ≥0∞}

def test : Expr := .bin .eq (.reg 1) (.const 1)

theorem run_at : C.p.procs[C.f]? = some (run C.sample (C.f+1) (C.f+3)) :=
  C.instructions 0 (by simp [code])

theorem small : 1 < 2^C.w := (by decide : 1 < 18).trans C.width

theorem leaf_eval {w : ℕ} {st : State} (hw : 3 < 2^w)
    (h : st.regs = argRegs [C.env,1,mp,x,D.n,base,dst,D.m])
    (hx : x+Child.space mp < 2^w) :
    evalArgs w st leafArgs = some [x,x+3*mp,base,dst] := by
  unfold Child.space at hx
  have h₁ : (Expr.reg 3).eval w st = some x := Expr.eval_reg_of_eq (by rw [h]; rfl)
  have h₂ : (Expr.reg 2).eval w st = some mp := Expr.eval_reg_of_eq (by rw [h]; rfl)
  refine evalArgs_cons h₁ (evalArgs_cons (Expr.eval_add h₁
    (Expr.eval_mul (Expr.eval_const hw) h₂ (by omega)) (by omega)) ?_)
  simp only [evalArgs,Expr.eval,h]
  rfl

theorem leaf_body (X : Source D.graph N) (hx : x+Child.space mp < 2^C.w)
    (hb : base ≤ frontier N C.D j) (hj : j+C.fuel 1 ≤ C.J) (hT : 100 ≤ T) :
    let z := SplitOracle.atLeaf G 1 D.edges
    Body C.w C.p (run C.sample (C.f+1) (C.f+3)) [C.env,1,mp,x,D.n,base,dst,D.m] σ 0 T
      (job C.w C.P (input X (name ∘ D.ix) mp x) base dst 1)
      (· ≤ frontier N C.D (j+C.fuel 1))
      (result C.w C.P base (Child.status z) (receipt name dst z)) := by
  intro z st hf ω hw hg ho he
  have hfuel : C.fuel 1 = 1 := by simp [fuel]
  rw [hfuel] at hj
  have hy := C.cell_le hb
  have h₀ := C.fits hy hj
  let a := x+3*mp
  let r := (selected D.graph D.m).card
  let labels := Assn.list x (Child.data (name ∘ D.ix))
  let F := C.P * tail C.w (base+1) * labels
  let Q := Assn.list (x+D.m) (srcCells D.graph) * Assn.list (x+D.m+D.m) (dstCells D.graph) *
    Assn.list (a+1+1) (CentroidRoots.bits (selected D.graph D.m)).toList *
    Assn.list (a+1+1+D.m) (column D.n X.roots)
  let u := (a ↦ D.m) * (a+1 ↦ r) * (base ↦ 0) * Assn.free dst 2
  have h' : job C.w C.P (input X (name ∘ D.ix) mp x) base dst 1 = u*F*Q := by
    dsimp only [job,input,u,F,Q,labels,a,r]
    rw [split_tail (by omega : base < 2^C.w),Nat.mul_one]
    ac_rfl
  rw [h'] at ho
  have ho' := drop ho (Flat.mul (Flat.mul (Flat.mul (Flat.list _ _) (Flat.list _ _))
    (Flat.list _ _)) (Flat.list _ _))
  have hp : C.p.procs[C.f+3]? = some putLeaf := C.instructions 3 (by simp [code])
  have hc : Call C.w C.p (C.f+3) [x,a,base,dst] σ 0 (↑(48:ℕ)+1) u (·=base+1)
      (fun _ => (dst ↦ D.m) * (dst+1 ↦ x) * (base ↦ Child.leafResult 1 D.m r)) :=
    deterministic hp (putLeaf_meets C.small hp _ _ _ _ _ _ h₀)
      (by wram_no_rand) (by simp [putLeaf,Stmt.CallsIn])
      (Flat.mul (Flat.mul (Flat.cell _ _) (Flat.cell _ _)) (Flat.cell _ _))
  have hv := C.leaf_eval D ((by decide : 3 < 18).trans C.width) hg hx
  obtain ⟨s,t,y,hr,ht,hs,h₁,hpost⟩ := return_call (hc.frame
    (Flat.mul (Flat.mul (Flat.mul (Flat.cell _ _) (Flat.cell _ _)) (Flat.cell _ _))
      (Flat.free _ _)) F) 8 hw hv ho' he
  subst y
  have heval : test.eval C.w st = some 1 := Expr.eval_eq_true
    (Expr.eval_reg_of_eq (by rw [hg]; rfl)) (Expr.eval_const C.small) rfl C.small
  refine ⟨s,_,base+1,runs_cond_iff.mpr ⟨1,t,heval,hr,rfl⟩,?_,hs,by rwa [hfuel],
    hpost.mono ?_⟩
  · change ((test.size+t+1:ℕ):ℝ≥0∞)+1 ≤ T
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc (test.size : ℝ≥0∞) (t:ℝ≥0∞) 1]
    apply le_trans _ hT
    apply (add_le_add_right ht (test.size:ℝ≥0∞) |> fun h => add_le_add_left h 1).trans
    rw [show test.size = 3 by rfl,show argsSize leafArgs = 8 by rfl]
    norm_num
  · have hz : Child.status z = Child.leafResult 1 D.m r := by
      simp only [z,Child.atLeaf_status,D.edges_card,r,D.leaf_rank]
    rw [hz]
    unfold result
    refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le le_rfl (single name D x dst))
    dsimp only [F,labels]
    ac_rfl

theorem leaf (hT : 100 ≤ T) :
    C.Serves D name 1 σ 0 T (SplitOracle.atLeaf G 1 D.edges) := by
  apply serve
  intro mp x dst base j hm hn hx hd hb hj X
  exact call C.run_at (C.leaf_body D name X hx hb hj hT)

end GraphicMI.Ram.Fresh.Driver.Machine
