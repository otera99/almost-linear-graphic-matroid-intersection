module

public import GraphicMI.Ram.ArborCharge

/-! Evaluation of the two terminal queries and publication of their certificates. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Sampling Fresh.Driver Fresh.Arbor
open scoped ENNReal

variable {m n N b w l r y last emit : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}
    {a : Slots} {x : PackTrial.Addr} {hf : Heap} {st v z : State} {ω : Bits}

theorem eval_low (ha : Bounds m n w a) (hr : r ≤ m)
    (h : st.regs = argRegs (vs x a m N b (vertices G) l r)) :
    evalArgs w st (Arg.ask Arg.lower) = some (x.args m N b 1 (r-1) ++ [a.u m]) := by
  have ht := ha.fit
  simp [Arg.ask,Arg.query,Arg.lower,evalArgs,Expr.eval,BinOp.eval,h,vs,args,argRegs,
    PackTrial.Addr.args,show 1 < 2^w by omega,show r-1 < 2^w by omega]

theorem eval_high (h : st.regs = argRegs (vs x a m N b (vertices G) l r))
    (h' : v.regs = Function.update st.regs 16 y) :
    evalArgs w v Arg.upper = some ((restart x y).args m N b 1 r ++ [a.u m]) := by
  simp [Arg.upper,Arg.query,evalArgs,Expr.eval,h,h',vs,args,argRegs,restart,PackTrial.Addr.args]

theorem eval_emit (h : st.regs = argRegs (vs x a m N b (vertices G) l r))
    (h' : v.regs = Function.update st.regs 16 y) (h'' : z.regs = Function.update v.regs 17 last)
    (hx : x.base+1 < 2^w) (hy : y+1 < 2^w) :
    evalArgs w z Arg.emit = some [m,vertices G,r,a.x,x.base+1,y+1,a.h,a.d,last] := by
  simp [Arg.emit,evalArgs,Expr.eval,BinOp.eval,h,h',h'',vs,args,argRegs,
    show 1 < 2^w by omega,hx,hy]

set_option maxHeartbeats 1200000 in
theorem publish_final (Y : G.Packed (r-1)) (B : G.Packed r)
    (hp : p.HasAt emit (emitCode emit)) (ha : Bounds m n w a)
    (hb : (⟨r,Y,B⟩ : Boundary G).Valid) (hw : WordsOk w z)
    (heval : evalArgs w z Arg.emit = some [m,vertices G,r,a.x,x.base+1,y+1,a.h,a.d,last])
    (ho : Owned w hf (startAt G (restart (restart x y) last) a w *
      Assn.list (y+1) (ColorPublisher.colors B.blocks) *
      Assn.list (x.base+1) (ColorPublisher.colors Y.blocks)) z) :
    ∃ z' t, Runs w p ω (returning 18 emit Arg.emit) z (.returned last) z' t ∧
      t ≤ emitTime m+100 ∧ z'.pos = z.pos ∧
      Owned w hf (ArborTrial.endAt G x a w (some ⟨r,Y,B⟩) last) z' := by
  let D : Boundary G := ⟨r,Y,B⟩
  let F := PackTrial.input G (fun _ => 1) x * tail w last
  have he : startAt G (restart (restart x y) last) a w *
      Assn.list (y+1) (ColorPublisher.colors B.blocks) *
      Assn.list (x.base+1) (ColorPublisher.colors Y.blocks) =
      ready D a.x (x.base+1) (y+1) a.h a.d * F * Assn.list (a.u m) (flags (graph G)) := by
    dsimp only [D,F,startAt,extra,beforeQuery,PackTrial.before,PackTrial.input,restart,ready]
    ac_rfl
  rw [he] at ho
  obtain ⟨z',t,d,hr,ht,hpos,hd,hpost⟩ :=
    return_call (Call.frame
      (publish_call D a.x (x.base+1) (y+1) a.h a.d last hp hb ha.x ha.h ha.d ha.small ha.wide
        (σ := skipBits z.pos ω)) (ready_flat _ _ _ _ _ _) F) 18 hw heval
      (drop ho (Flat.list _ _)) rfl
  subst d
  have hcost : t+1 ≤ emitTime m+1+(argsSize Arg.emit+4) := by exact_mod_cast ht
  have hs : argsSize Arg.emit ≤ 80 := by decide
  have hh : answer a.d (some D) * F = ArborTrial.endAt G x a w (some D) last := by
    unfold F ArborTrial.endAt
    ac_rfl
  rw [hh] at hpost
  exact ⟨z',t,hr,by omega,hpos,hpost⟩

end GraphicMI.Ram.ArborTrial
