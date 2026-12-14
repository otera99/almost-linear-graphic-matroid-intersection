module

public import GraphicMI.Ram.PackFront

/-! Transport a pure integer computation into an oracle program.
In particular, repeated integer trials make no further comparisons,
even in the presence of an unbounded number of rejections. -/

@[expose] public section
namespace GraphicMI.Ram.PackCompare

open WordRAM Rank

variable {W k f : ℕ} {p : Program} {code : List Stmt}
    {ω : Bits} {st z : State} {o : Outcome} {s : Stmt}

theorem integer_lift {σ : Type} (O : Oracle σ) (ds : σ) (hpub : O.isPriv = fun _ => false)
    (hslot : ∀ i ≥ f, O.call i = none)
    (hp : p.HasAt f code) (hr : Runs W (Padded.program f code) ω s st o z k) :
    RunsO O W p ω s st ds o z ds k := by
  induction k using Nat.strong_induction_on generalizing s st o z with
  | _ k ih =>
    cases s with
    | nop | assign | store | ret | rand =>
      simpa [runsO_nop_iff,runsO_assign_iff,runsO_store_iff,runsO_ret_iff,runsO_rand_iff,
        hpub,Expr.evalOut_false,runs_nop_iff,runs_assign_iff,runs_store_iff,runs_ret_iff,
        runs_rand_iff] using hr
    | seq x y =>
      rcases runs_seq_iff.mp hr with
        ⟨u,t,h₁,hu,rfl⟩ | ⟨v,t,l,h₁,h₂,rfl⟩
      · exact runsO_seq_iff.mpr (.inl ⟨_,_,ih t (by omega) h₁,hu,rfl⟩)
      · exact runsO_seq_iff.mpr (.inr ⟨_,_,_,_,ih t (by omega) h₁,ih l (by omega) h₂,rfl⟩)
    | cond e x y =>
      obtain ⟨v,t,he,h₁,rfl⟩ := runs_cond_iff.mp hr
      exact runsO_cond_iff.mpr ⟨v,_,by rwa [hpub,Expr.evalOut_false],ih t (by omega) h₁,rfl⟩
    | loop e x =>
      rcases runs_loop_iff.mp hr with ⟨he,ho,rfl,hk⟩ |
        ⟨v,u,t,he,hv,h₁,ho,rfl⟩ | ⟨v,a,t,l,he,hv,h₁,h₂,rfl⟩
      · exact runsO_loop_iff.mpr (.inl ⟨by rwa [hpub,Expr.evalOut_false],ho,rfl,rfl,hk⟩)
      · exact runsO_loop_iff.mpr (.inr (.inl ⟨v,_,_,by rwa [hpub,Expr.evalOut_false],
          hv,ih t (by omega) h₁,ho,rfl⟩))
      · exact runsO_loop_iff.mpr (.inr (.inr ⟨v,_,_,_,_,by rwa [hpub,Expr.evalOut_false],
          hv,ih t (by omega) h₁,ih l (by omega) h₂,rfl⟩))
    | call r i args =>
      obtain ⟨vs,body,o',a,t,he,hb,h₁,ho,rfl,rfl⟩ := runs_call_iff.mp hr
      have hbody := (Padded.lookup hp hb h₁).1
      have hi : f ≤ i := by
        by_contra! hlt
        have hs : (Padded.program f code).procs[i]? = some (.call 0 (f+code.length) []) := by
          dsimp only [Padded.program]
          rw [List.getElem?_append_left (by simpa using hlt)]
          simp [hlt]
        rw [hs] at hb
        cases hb
        exact Padded.stuck h₁
      exact (runsO_call_proc_iff (hslot i hi)).mpr
        ⟨vs,_,_,_,_,by rwa [hpub,evalArgsOut_false],hbody,ih t (by omega) h₁,ho,rfl,rfl⟩

theorem no_comparison (q : Queries) (hp : p.HasAt 21 code)
    (hr : Runs W (Padded.program 21 code) ω s st o z k) :
    RunsO (oracle q) W p ω s st () o z () k ∧
      ∀ log, RunsO (oracle q).withLog W p ω s st ((),log) o z ((),log) k := by
  have hslot (i : ℕ) (hi : 21 ≤ i) : (oracle q).call i = none := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm]
    rfl
  exact ⟨integer_lift _ _ rfl hslot hp hr,fun log => integer_lift _ _ rfl
    (fun i hi => by simp [Oracle.withLog,hslot i hi]) hp hr⟩

end GraphicMI.Ram.PackCompare
