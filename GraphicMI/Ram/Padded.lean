module

public import GraphicMI.Ram.TrialSetupRun

/-!
# Isolating a deterministic procedure list within a randomized program

Place the block at its actual offset, with no following procedures and
an invalid call in every earlier slot. Any terminating execution in
this temporary program can only have reached procedures in the block.
It therefore transfers to the real program without reading random bits,
regardless of the calling environment or the other procedures.

The induction follows WordRAM.Wide.Pos.runs_keepsPos (Apache 2.0), with
an additional simulation conclusion and no closure assumption on calls.
-/

@[expose] public section

namespace GraphicMI.Ram
open WordRAM WordRAM.Sep

namespace Padded

def program (f : ℕ) (code : List Stmt) : Program :=
  ⟨List.replicate f (.call 0 (f+code.length) []) ++ code⟩

theorem placed (f : ℕ) (code : List Stmt) : (program f code).HasAt f code := by
  intro i hi
  dsimp only [program]
  rw [List.getElem?_append_right (by simp),List.length_replicate,
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]

variable {w f k : ℕ} {code : List Stmt} {st st' : State} {o : Outcome} {ω : Bits}
    {p : Program} {s : Stmt}

theorem stuck : ¬ Runs w (program f code) ω (.call 0 (f+code.length) []) st o st' k := by
  intro h
  obtain ⟨_,_,_,_,_,_,hbody,_⟩ := runs_call_iff.mp h
  rw [List.getElem?_eq_none (by simp [program])] at hbody
  contradiction

theorem lookup {i : ℕ} (hp : p.HasAt f code)
    (hb : (program f code).procs[i]? = some s) (h : Runs w (program f code) ω s st o st' k) :
    p.procs[i]? = some s ∧ s ∈ code := by
  by_cases hlt : i < f
  · have hs : (program f code).procs[i]? = some (.call 0 (f+code.length) []) := by
      dsimp only [program]
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
    rw [hs] at hb
    cases hb
    exact (stuck h).elim
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
  have hj : j < code.length := by
    by_contra! hnot
    rw [List.getElem?_eq_none (by simp [program,hnot])] at hb
    contradiction
  rw [placed f code j hj] at hb
  cases hb
  exact ⟨hp j hj,List.getElem_mem _⟩

theorem transport (hp : p.HasAt f code) (hd : ∀ t ∈ code, t.NoRand)
    (h : Runs w (program f code) ω s st o st' k) (hs : s.NoRand) :
    Runs w p ω s st o st' k ∧ st'.pos = st.pos := by
  induction k using Nat.strong_induction_on generalizing st st' o s with
  | _ k ih =>
  cases s with
  | nop =>
    refine ⟨runs_nop_iff.mpr (runs_nop_iff.mp h),?_⟩
    obtain ⟨_,rfl,_⟩ := runs_nop_iff.mp h
    rfl
  | assign r e =>
    refine ⟨runs_assign_iff.mpr (runs_assign_iff.mp h),?_⟩
    obtain ⟨_,_,_,rfl,_⟩ := runs_assign_iff.mp h
    rfl
  | store a e =>
    refine ⟨runs_store_iff.mpr (runs_store_iff.mp h),?_⟩
    obtain ⟨_,_,_,_,_,rfl,_⟩ := runs_store_iff.mp h
    rfl
  | ret e =>
    refine ⟨runs_ret_iff.mpr (runs_ret_iff.mp h),?_⟩
    obtain ⟨_,_,_,rfl,_⟩ := runs_ret_iff.mp h
    rfl
  | rand r => exact absurd hs (by simp [Stmt.NoRand])
  | seq u v =>
    rcases runs_seq_iff.mp h with ⟨x,t,h₁,ho,rfl⟩ | ⟨a,t,b,h₁,h₂,rfl⟩
    · obtain ⟨h₁',ha⟩ := ih t (by omega) h₁ hs.1
      exact ⟨runs_seq_iff.mpr (.inl ⟨x,t,h₁',ho,rfl⟩),ha⟩
    · obtain ⟨h₁',ha⟩ := ih t (by omega) h₁ hs.1
      obtain ⟨h₂',hb⟩ := ih b (by omega) h₂ hs.2
      exact ⟨runs_seq_iff.mpr (.inr ⟨a,t,b,h₁',h₂',rfl⟩),hb.trans ha⟩
  | cond e u v =>
    obtain ⟨x,t,hx,h₁,rfl⟩ := runs_cond_iff.mp h
    have hn : (if x = 0 then v else u).NoRand := by split; exact hs.2; exact hs.1
    obtain ⟨h₁',ha⟩ := ih t (by omega) h₁ hn
    exact ⟨runs_cond_iff.mpr ⟨x,t,hx,h₁',rfl⟩,ha⟩
  | loop e u =>
    rcases runs_loop_iff.mp h with ⟨he,rfl,rfl,rfl⟩ | ⟨x,y,t,hx,hne,h₁,ho,rfl⟩ |
      ⟨x,a,t,b,hx,hne,h₁,h₂,rfl⟩
    · exact ⟨runs_loop_iff.mpr (.inl ⟨he,rfl,rfl,rfl⟩),rfl⟩
    · obtain ⟨h₁',ha⟩ := ih t (by omega) h₁ hs
      exact ⟨runs_loop_iff.mpr (.inr (.inl ⟨x,y,t,hx,hne,h₁',ho,rfl⟩)),ha⟩
    · obtain ⟨h₁',ha⟩ := ih t (by omega) h₁ hs
      obtain ⟨h₂',hb⟩ := ih b (by omega) h₂ hs
      exact ⟨runs_loop_iff.mpr (.inr (.inr ⟨x,a,t,b,hx,hne,h₁',h₂',rfl⟩)),hb.trans ha⟩
  | call r i args =>
    obtain ⟨vs,body,o₁,a,t,hv,hb,h₁,ho,rfl,rfl⟩ := runs_call_iff.mp h
    obtain ⟨had,hm⟩ := lookup hp hb h₁
    obtain ⟨h₁',ha⟩ := ih t (by omega) h₁ (hd body hm)
    exact ⟨runs_call_iff.mpr ⟨vs,body,o₁,a,t,hv,had,h₁',ho,rfl,rfl⟩,ha⟩

theorem keeps (hd : ∀ t ∈ code, t.NoRand) {i : ℕ}
    (hb : (program f code).procs[i]? = some s) : Wide.KeepsPos w (program f code) i := by
  refine ⟨s,hb,?_⟩
  intro ω st o st' k h
  exact (transport (placed f code) hd h (hd _ (lookup (placed f code) hb h).2)).2

end Padded

namespace TrialSetup

theorem Owned.call_at {w f T : ℕ} {hf : Heap} {st : State} {p : Program}
    {args : List Expr} {vs : List ℕ} {code : List Stmt} {α : Type*} {S : Spec α} {x : α}
    (r : ℕ) (ω : Bits) (hp : p.HasAt f code) (hd : ∀ t ∈ code, t.NoRand)
    (hm : Meets w (Padded.program f code) f (S.withCost fun _ _ => T))
    (hw : WordsOk w st) (hvs : evalArgs w st args = some vs)
    (ho : Owned w hf (S.pre x vs) st) (hQ : ∀ y, Flat (S.post x vs y)) :
    ∃ z k y, Runs w p ω (.call r f args) st .normal z k ∧
      z.pos = st.pos ∧ z.regs = Function.update st.regs r y ∧
      k ≤ argsSize args + T + 1 ∧ Owned w hf (S.post x vs y) z := by
  obtain ⟨z,k,y,hr,hrest⟩ := Owned.call r ω hm (Padded.keeps hd hm.choose_spec.1) hw hvs ho hQ
  exact ⟨z,k,y,(Padded.transport hp hd hr (by simp [Stmt.NoRand])).1,hrest⟩

end TrialSetup
end GraphicMI.Ram
