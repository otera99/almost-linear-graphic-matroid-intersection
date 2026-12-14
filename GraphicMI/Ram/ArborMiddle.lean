module

public import GraphicMI.Ram.ArborCharge

/-! The middle query selects a half by scanning its actual color column. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

variable {m n k N b w f l r y z : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    {a : Slots} {x : PackTrial.Addr} {hf : Heap} {st v u : State} {ω : Bits}

theorem scan_call (Y : G.Packed k) (hp : p.procs[f]? = some ColorPath.scan)
    (hw : 1 < 2^w) (s : ℕ) (σ : Bits) :
    Call w p f [m,s] σ 0 ((30*m+20:ℕ)+1:ℝ≥0∞)
      (Assn.list s (ColorPublisher.colors Y.blocks)) (·=ColorPath.find Y.blocks m)
      (fun _ => Assn.list s (ColorPublisher.colors Y.blocks)) := by
  intro st args hf ω reg hst hv ho _
  have hP : p.HasAt f [ColorPath.scan] := by
    intro i hi
    have hi' : i = 0 := by simp at hi; omega
    subst i; exact hp
  have hpre : Owned w hf ((ColorPath.scanSpec Y.blocks).pre () [m,s]) st := by
    refine ho.mono (le_trans ?_ (Assn.le_iSup_of s le_rfl))
    rw [Assn.pure_of_holds (show [m,s] = [m,s] from rfl),one_mul]
  obtain ⟨t,i,j,hr,ht,hreg,hcost,g,hpost,hrest⟩ := Owned.call_at reg ω hP
    (by intro a ha; simp at ha; subst a; wram_no_rand)
    (ColorPath.scan_meets Y.blocks (Padded.placed f [ColorPath.scan]).head hw)
    hst hv hpre (by
      intro
      unfold ColorPath.scanSpec
      dsimp only
      apply Flat.sup
      intro
      exact Flat.mul (Flat.pure _) (Flat.list _ _))
  obtain ⟨s',hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨he,hj⟩,ho'⟩ := Assn.pure_mul_apply.mp hpost
  cases he
  refine ⟨t,i,j,hr,(Nat.cast_le.mpr hcost).trans ?_,ht,hreg,hj,g,ho',hrest⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc,add_comm]

theorem eval_test (ha : Bounds m n w a) (hl : l ≤ r) (hr : r ≤ m)
    (h : st.regs = argRegs (vs x a m N b (vertices G) l r)) :
    Arg.test.eval w st = some (if l+1 < r then 1 else 0) := by
  have ht := ha.fit
  have he : (if l+1 < r then 1 else 0) < 2^w := by split <;> omega
  simp [Arg.test,Expr.eval,BinOp.eval,h,vs,args,argRegs,he,show 1 < 2^w by omega,
    show l+1 < 2^w by omega]

theorem eval_mid (ha : Bounds m n w a) (hl : l ≤ r) (hr : r ≤ m)
    (h : st.regs = argRegs (vs x a m N b (vertices G) l r)) :
    evalArgs w st (Arg.ask Arg.mid) = some (x.args m N b 1 ((l+r)/2) ++ [a.u m]) := by
  have ht := ha.fit
  simp [Arg.ask,Arg.query,Arg.mid,evalArgs,Expr.eval,BinOp.eval,h,vs,args,argRegs,
    PackTrial.Addr.args,show 2 < 2^w by omega,show l+r < 2^w by omega,
    show (l+r)/2 < 2^w by omega]

theorem eval_scan (h : st.regs = argRegs (vs x a m N b (vertices G) l r))
    (h' : v.regs = Function.update st.regs 16 y) (hy : x.base+1 < 2^w) :
    evalArgs w v Arg.full = some [m,x.base+1] := by
  simp [Arg.full,evalArgs,Expr.eval,BinOp.eval,h,h',vs,args,argRegs,
    show 1 < 2^w by omega,hy]

theorem eval_next (ha : Bounds m n w a) (hl : l ≤ r) (hr : r ≤ m)
    (h : st.regs = argRegs (vs x a m N b (vertices G) l r))
    (h' : v.regs = Function.update st.regs 16 y)
    (h'' : u.regs = Function.update v.regs 17 z) :
    evalArgs w u (Arg.next (.reg 14) Arg.mid) =
      some (vs (restart x y) a m N b (vertices G) l ((l+r)/2)) ∧
    evalArgs w u (Arg.next Arg.mid (.reg 15)) =
      some (vs (restart x y) a m N b (vertices G) ((l+r)/2) r) ∧
    (Expr.bin .eq (.reg 17) (.reg 0)).eval w u = some (if z = m then 1 else 0) := by
  have ht := ha.fit
  have he : (if z = m then 1 else 0) < 2^w := by split <;> omega
  simp [Arg.next,Arg.mid,evalArgs,Expr.eval,BinOp.eval,h,h',h'',vs,args,restart,argRegs,
    he,show 2 < 2^w by omega,show l+r < 2^w by omega,show (l+r)/2 < 2^w by omega]

end GraphicMI.Ram.ArborTrial
