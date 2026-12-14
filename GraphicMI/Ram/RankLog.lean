module

public import WordRAM.OracleExec

/-! A run of an oracle program admits a log of all queries without
altering the output, random bits, or cost. Every query consumes at
least one step, so the same time bound applies to the query count. -/

@[expose] public section

namespace GraphicMI.Ram.Rank
open WordRAM

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
  {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ}

theorem log_run (h : RunsO O w p ω s st ds o st' ds' c) (L : List (ℕ × List ℕ)) :
    ∃ L', RunsO O.withLog w p ω s st (ds,L) o st' (ds',L') c ∧ L'.length ≤ L.length + c := by
  induction c using Nat.strong_induction_on generalizing s st ds o st' ds' L with
  | ind c ih =>
    cases s with
    | nop | assign | store | rand | ret =>
      refine ⟨L, ?_, Nat.le_add_right _ _⟩
      simpa [Oracle.withLog, runsO_nop_iff, runsO_assign_iff, runsO_store_iff,
        runsO_rand_iff, runsO_ret_iff] using h
    | seq s t =>
      rcases runsO_seq_iff.mp h with
        ⟨u,k,h₁,hu,hc⟩ | ⟨st₁,ds₁,k,l,h₁,h₂,hc⟩
      · obtain ⟨L',hr,hl⟩ := ih k (by omega) h₁ L
        exact ⟨L', runsO_seq_iff.mpr (.inl ⟨u,k,hr,hu,hc⟩), by omega⟩
      · obtain ⟨L₁,hr,hl⟩ := ih k (by omega) h₁ L
        obtain ⟨L₂,hr',hl'⟩ := ih l (by omega) h₂ L₁
        exact ⟨L₂, runsO_seq_iff.mpr (.inr ⟨_,_,k,l,hr,hr',hc⟩), by omega⟩
    | cond e s t =>
      obtain ⟨v,k,he,h₁,hc⟩ := runsO_cond_iff.mp h
      obtain ⟨L',hr,hl⟩ := ih k (by omega) h₁ L
      exact ⟨L', runsO_cond_iff.mpr ⟨v,k,he,hr,hc⟩, by omega⟩
    | loop e s =>
      rcases runsO_loop_iff.mp h with ⟨he,ho,hst,hds,hc⟩ |
        ⟨v,u,k,he,hv,h₁,ho,hc⟩ | ⟨v,st₁,ds₁,k,l,he,hv,h₁,h₂,hc⟩
      · exact ⟨L, runsO_loop_iff.mpr (.inl ⟨he,ho,hst,by rw [hds],hc⟩), by omega⟩
      · obtain ⟨L',hr,hl⟩ := ih k (by omega) h₁ L
        exact ⟨L', runsO_loop_iff.mpr (.inr (.inl ⟨v,u,k,he,hv,hr,ho,hc⟩)), by omega⟩
      · obtain ⟨L₁,hr,hl⟩ := ih k (by omega) h₁ L
        obtain ⟨L₂,hr',hl'⟩ := ih l (by omega) h₂ L₁
        exact ⟨L₂, runsO_loop_iff.mpr (.inr (.inr ⟨v,_,_,k,l,he,hv,hr,hr',hc⟩)), by omega⟩
    | call r f args =>
      cases hO : O.call f with
      | none =>
        obtain ⟨vs,body,o₁,st₁,k,he,hp,h₁,ho,hst,hc⟩ := (runsO_call_proc_iff hO).mp h
        obtain ⟨L',hr,hl⟩ := ih k (by omega) h₁ L
        have hO' : O.withLog.call f = none := by simp [Oracle.withLog,hO]
        exact ⟨L', (runsO_call_proc_iff hO').mpr
          ⟨vs,body,o₁,st₁,k,he,hp,hr,ho,hst,hc⟩, by omega⟩
      | some fn =>
        obtain ⟨vs,u,he,hfn,hu,ho,hst,hc⟩ := (runsO_call_oracle_iff hO).mp h
        have hO' : O.withLog.call f = some (fun (s,log) xs =>
            (fn s xs).map (fun (v,s') => (v,s',log ++ [(f,xs)]))) := by
          simp [Oracle.withLog,hO]
        exact ⟨L ++ [(f,vs)], (runsO_call_oracle_iff hO').mpr
          ⟨vs,u,he,by simp [hfn],hu,ho,hst,hc⟩, by simp; omega⟩

theorem log_runsTo {input out : List ℕ} (h : RunsToO O w p ds input ω out ds' c) :
    ∃ L, RunsToO O.withLog w p (ds,[]) input ω out (ds',L) c ∧ L.length ≤ c := by
  obtain ⟨o,st,hr,hp,he⟩ := runsToO_iff_exists_runsO.mp h
  obtain ⟨L,hr',hl⟩ := log_run hr []
  exact ⟨L, runsToO_iff_exists_runsO.mpr ⟨o,st,hr',hp,he⟩, by simpa using hl⟩

end GraphicMI.Ram.Rank
