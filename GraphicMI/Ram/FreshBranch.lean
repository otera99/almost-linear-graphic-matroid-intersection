module

public import GraphicMI.Ram.FreshLeaf

/-!
# A single internal unit-profit call

A node reserves its answer cell, executes the sampled split, then calls
the verifier on the two compact presentations at the exact bit suffix.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver.Machine
open WordRAM WordRAM.Sep TrialSetup CentroidRoots LGraph
open scoped ENNReal

variable {V E : Type*} {G : LGraph V E} {N b A k mp x base dst j : ℕ}
    (C : Machine N b A) (D : Local G N) (name : E → ℕ)
    (hk : 2 ≤ k) (hu : k ≤ N)
    {σ : Bits} {T : ℝ≥0∞}

theorem node_eval {st : State}
    (h : st.regs = argRegs [C.env,k,mp,x,D.n,base,dst,D.m]) (hb : base+1 < 2^C.w) :
    evalArgs C.w st nodeArgs = some [C.env,k,mp,x,D.n,base+1] := by
  iterate 5 refine evalArgs_cons (Expr.eval_reg_of_eq (by rw [h]; rfl)) ?_
  exact evalArgs_cons (Expr.eval_add (Expr.eval_reg_of_eq (by rw [h]; rfl)) (Expr.eval_const C.small) hb) rfl

theorem inner_eval {st : State} {y : ℕ}
    (h : st.regs = Function.update (argRegs [C.env,k,mp,x,D.n,base,dst,D.m]) 8 y)
    (hb : base+1 < 2^C.w) (hs : k < 2^C.w) :
    evalArgs C.w st innerArgs = some [C.env,1,D.m,k/2,k-k/2,base+1,y,base,dst] := by
  have he : (Expr.reg 1).eval C.w st = some k := Expr.eval_reg_of_eq (by rw [h]; rfl)
  have hd := Expr.eval_div he (Expr.eval_const ((by decide : 2 < 18).trans C.width)) hs
  refine evalArgs_cons (Expr.eval_reg_of_eq (by rw [h]; rfl)) (evalArgs_cons (Expr.eval_const C.small) ?_)
  refine evalArgs_cons (Expr.eval_reg_of_eq (by rw [h]; rfl)) (evalArgs_cons hd ?_)
  refine evalArgs_cons (Expr.eval_sub he hd hs) (evalArgs_cons
    (Expr.eval_add (Expr.eval_reg_of_eq (by rw [h]; rfl)) (Expr.eval_const C.small) hb) ?_)
  simp only [evalArgs,Expr.eval,h]
  rfl

theorem branch_cost {u v : ℕ} {Z : ℝ≥0∞}
    (hu : (u:ℝ≥0∞) ≤ T + argsSize nodeArgs)
    (hv : (v:ℝ≥0∞)+1 ≤ Z + ((argsSize innerArgs+4:ℕ):ℝ≥0∞)) :
    ((test.size+(u+v+1)+1:ℕ):ℝ≥0∞)+1 ≤ T+Z+100 := by
  have ht : argsSize innerArgs ≤ 40 := by decide
  have hv' := hv.trans (add_le_add_right (Nat.cast_le (α := ℝ≥0∞) |>.mpr (Nat.add_le_add_right ht 4)) _)
  rw [show argsSize nodeArgs = 8 by rfl] at hu
  rw [show test.size = 3 by rfl]
  calc
    _ = (u:ℝ≥0∞)+(v+1:ℝ≥0∞)+3+1+1 := by push_cast; ac_rfl
    _ ≤ _ := (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add hu hv') 3) 1) 1).trans
      (by norm_num; ring_nf; gcongr; norm_num)

variable {a q : ℕ} {τ : Tape b A (D.ticket hk hu)} {z : Option (G.Blocks k D.edges)}

set_option maxHeartbeats 1400000 in
theorem branch (hn : ∀ i, name i < C.M) (ha : (C.s.sampler A (D.ticket hk hu)).read σ = some (a,τ))
    (next : ∀ {out ans base dst j : ℕ}, out+Child.bothSpace D.m < 2^C.w →
      dst+2*k < 2^C.w → base ≤ frontier N C.D j → j+C.fuel (k/2)+C.fuel (k-k/2) ≤ C.J →
      let I := D.result C.Q C.c hk hu (fun _ => 1) τ
      Call C.w C.p (C.f+1) [C.env,1,D.m,k/2,k-k/2,out,base,ans,dst] (skipBits a σ) q T
        (C.P * Child.both D.graph D.graph I.toLeft I.toRight (name ∘ D.ix) out *
          tail C.w base * (ans ↦ 0) * Assn.free dst (2*k))
        (· ≤ frontier N C.D (j+C.fuel (k/2)+C.fuel (k-k/2)))
        (result C.w C.P ans (Child.status z) (receipt name dst z))) :
    C.Serves D name k σ (a+q)
      (C.s.bill A (D.ticket hk hu) σ+C.T*((D.m+1:ℕ):ℝ≥0∞)+T+100) z := by
  apply serve
  intro mp x dst base j hm hn' hx hd hb hj X
  apply call C.run_at
  intro st hf ω hw hg ho he
  have hy := C.cell_le hb
  have hfuel := C.fuel_split hk
  rw [hfuel,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc] at hj
  have h₀ := C.fits hy (by omega)
  have hv := C.node_eval D hg h₀
  have hslot : job C.w C.P (input X (name ∘ D.ix) mp x) base dst k =
      (C.P * input X (name ∘ D.ix) mp x * tail C.w (base+1)) *
      ((base ↦ 0) * Assn.free dst (2*k)) := by
    unfold job
    rw [split_tail (by omega : base < 2^C.w)]
    ac_rfl
  rw [hslot] at ho
  obtain ⟨_,h₁,hpost⟩ := ho.split (Flat.mul (Flat.mul C.flat (input_flat _ _ _ _)) (Flat.free _ _))
  have hread : (C.s.sampler A (ticket D.m hk hu)).read (skipBits st.pos ω) = some (a,τ) := he.symm ▸ ha
  obtain ⟨s,u,y,hr,ht,hs,hy',hb',ho',hs'⟩ := C.node X (name ∘ D.ix)
    (fun _ => hn _) hm hn' hx D.size hk hu (by omega) hy 8 hw hv h₁ hread
  have hi := Local.result_eq D C.Q C.c hk hu (fun _ => 1) τ X
  simp only [Function.comp_def] at hi
  rw [← hi] at hs'
  have hf' := hpost hs'
  rw [←mul_assoc] at hf'
  have hk₀ : k < 2^C.w := by have h := hw.1 1; rw [hg] at h; exact h
  have hv' := C.inner_eval D (hy'.trans (by rw [hg])) h₀ hk₀
  have hσ : skipBits s.pos ω = skipBits a σ := by rw [hs,←offset_add,he]
  obtain ⟨s',v,z',hr',ht',hs'',hj',ho''⟩ := return_call (next ho' hd hb' hj) 9
    (hr.wordsOk hw).1 hv' hf' hσ
  have heval : test.eval C.w st = some 0 := Expr.eval_eq_false
    (Expr.eval_reg_of_eq (show st.regs 1 = k by rw [hg]; rfl)) (Expr.eval_const C.small)
    (by omega) C.small
  rw [he] at ht
  refine ⟨s',_,z',runs_cond_iff.mpr ⟨0,_,heval,
    runs_seq_iff.mpr (.inr ⟨_,_,_,hr,hr',rfl⟩),rfl⟩,
    branch_cost ht ht',by rw [hs'',hs,Nat.add_assoc],?_,ho''⟩
  rwa [hfuel,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]

end GraphicMI.Ram.Fresh.Driver.Machine
