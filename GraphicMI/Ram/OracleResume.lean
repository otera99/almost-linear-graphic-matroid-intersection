module

public import WordRAM.OracleExec

/-!
# Calling a deterministic comparison program after a randomized prefix

The entry at address zero may move, provided the program never calls
that address itself. The remaining procedures preserve their addresses.
-/

@[expose] public section
namespace GraphicMI.Ram

open WordRAM

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p p' : Program} {ω : ℕ → Bool}
  {s : Stmt} {st z : State} {u v : σ} {o : Outcome} {k : ℕ}

structure Resumes (p p' : Program) : Prop where
  det : p.IsDeterministic
  closed : ∀ b ∈ p.procs, ¬ b.DirectCalls 0
  keep : ∀ f, f ≠ 0 → ∀ b, p.procs[f]? = some b → p'.procs[f]? = some b

theorem Resumes.replay (hp : Resumes p p') (h : RunsO O w p ω s st u o z v k)
    (hn : s.NoRand) (hc : ¬ s.DirectCalls 0) (j : ℕ) :
    RunsO O w p' ω s {st with pos := j} u o {z with pos := j} v k := by
  induction k using Nat.strong_induction_on generalizing s st u o z v with
  | ind k ih =>
    cases s with
    | nop =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := runsO_nop_iff.mp h
      exact runsO_nop_iff.mpr ⟨rfl,rfl,rfl,rfl⟩
    | rand => exact absurd hn (by simp [Stmt.NoRand])
    | assign r e =>
      obtain ⟨a,he,rfl,rfl,rfl,rfl⟩ := runsO_assign_iff.mp h
      exact runsO_assign_iff.mpr ⟨a,by rwa [Expr.evalOut_with_pos],rfl,rfl,rfl,rfl⟩
    | store a e =>
      obtain ⟨x,y,hx,hy,hp,rfl,rfl,rfl,rfl⟩ := runsO_store_iff.mp h
      exact runsO_store_iff.mpr ⟨x,y,by rwa [Expr.evalOut_with_pos],by rwa [Expr.evalOut_with_pos],
        hp,rfl,rfl,rfl,rfl⟩
    | ret e =>
      obtain ⟨a,he,rfl,rfl,rfl,rfl⟩ := runsO_ret_iff.mp h
      exact runsO_ret_iff.mpr ⟨a,by rwa [Expr.evalOut_with_pos],rfl,rfl,rfl,rfl⟩
    | seq s t =>
      have hl : ¬ s.DirectCalls 0 := fun h => hc (.inl h)
      have hr : ¬ t.DirectCalls 0 := fun h => hc (.inr h)
      rcases runsO_seq_iff.mp h with ⟨a,k,h₁,ho,rfl⟩ | ⟨st₁,u₁,k,l,h₁,h₂,rfl⟩
      · exact runsO_seq_iff.mpr (.inl ⟨a,k,ih k (by omega) h₁ hn.1 hl,ho,rfl⟩)
      · exact runsO_seq_iff.mpr (.inr ⟨_,_,k,l,ih k (by omega) h₁ hn.1 hl,
          ih l (by omega) h₂ hn.2 hr,rfl⟩)
    | cond e s t =>
      obtain ⟨x,k,he,h₁,rfl⟩ := runsO_cond_iff.mp h
      refine runsO_cond_iff.mpr ⟨x,k,by rwa [Expr.evalOut_with_pos],ih k (by omega) h₁ ?_ ?_,rfl⟩
      · split
        · exact hn.2
        · exact hn.1
      · split
        · exact fun h => hc (.inr h)
        · exact fun h => hc (.inl h)
    | loop e s =>
      rcases runsO_loop_iff.mp h with ⟨he,rfl,rfl,rfl,rfl⟩ | ⟨x,y,k,he,hx,h₁,ho,rfl⟩ |
        ⟨x,st₁,u₁,k,l,he,hx,h₁,h₂,rfl⟩
      · exact runsO_loop_iff.mpr (.inl ⟨by rwa [Expr.evalOut_with_pos],rfl,rfl,rfl,rfl⟩)
      · exact runsO_loop_iff.mpr (.inr (.inl ⟨x,y,k,by rwa [Expr.evalOut_with_pos],hx,
          ih k (by omega) h₁ hn hc,ho,rfl⟩))
      · exact runsO_loop_iff.mpr (.inr (.inr ⟨x,_,_,k,l,by rwa [Expr.evalOut_with_pos],hx,
          ih k (by omega) h₁ hn hc,ih l (by omega) h₂ hn hc,rfl⟩))
    | call r f args =>
      cases hO : O.call f with
      | some fn =>
        obtain ⟨xs,a,he,hf,ha,rfl,rfl,rfl⟩ := (runsO_call_oracle_iff hO).mp h
        exact (runsO_call_oracle_iff hO).mpr
          ⟨xs,a,by rwa [evalArgsOut_with_pos],hf,ha,rfl,rfl,rfl⟩
      | none =>
        obtain ⟨xs,body,o₁,z₁,k,he,hb,h₁,rfl,rfl,rfl⟩ := (runsO_call_proc_iff hO).mp h
        have hmem : body ∈ p.procs := List.mem_of_getElem? hb
        exact (runsO_call_proc_iff hO).mpr
          ⟨xs,body,o₁,{z₁ with pos := j},k,by rwa [evalArgsOut_with_pos],hp.keep f hc body hb,
            ih k (by omega) h₁ (hp.det _ hmem) (hp.closed _ hmem),rfl,rfl,rfl⟩

/-- Move the original entry to index f and take its length argument
from register zero, using the current memory and coin position. -/
theorem Resumes.call {f : ℕ} {xs ys : List ℕ} (hp : Resumes p p')
    (h0 : O.call 0 = none) (hf : O.call f = none) (hb : p'.procs[f]? = p.procs[0]?)
    (hr : RunsToO O w p u xs ω ys v k)
    (hlen : st.regs 0 = xs.length) (hmem : st.mem = initMem xs) :
    ∃ st', RunsO O w p' ω (.call 0 f [.reg 0]) st u .normal st' v k ∧
      st'.pos = st.pos ∧ ys = (List.range (st'.regs 0)).map st'.mem := by
  obtain ⟨o,z,hz,_,hy⟩ := runsToO_iff_exists_runsO.mp hr
  obtain ⟨args,body,o₁,z₁,c,he,hb₁,h₁,rfl,rfl,rfl⟩ := (runsO_call_proc_iff h0).mp hz
  have harg : args = [xs.length] := by
    simp only [evalArgsOut,Expr.evalOut] at he
    split at he <;> simp_all
  subst args
  have hbody : body ∈ p.procs := List.mem_of_getElem? hb₁
  refine ⟨{z₁ with regs := Function.update st.regs 0 o₁.value, pos := st.pos},
    (runsO_call_proc_iff hf).mpr ⟨[xs.length],body,o₁,{z₁ with pos := st.pos},c,
      by simp [evalArgsOut,Expr.evalOut,hlen],hb.trans hb₁,?_,rfl,rfl,rfl⟩,rfl,?_⟩
  · rw [hmem]
    exact hp.replay h₁ (hp.det _ hbody) (hp.closed _ hbody) st.pos
  · simpa only [Function.update_self] using hy

end GraphicMI.Ram
