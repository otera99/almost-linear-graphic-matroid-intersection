module

public import GraphicMI.Ram.PackCompare
public import GraphicMI.Ram.Padded
public import WordRAM.OracleProb

/-! Linking the deterministic comparison prefix to a randomized suffix.

The small prefix contains no calls to the dispatcher at index 0. Its
execution therefore transfers to the linked program and cannot change
the first bit position available to the suffix. Conversely a successful
execution inside the integer block cannot reach the comparison oracles.
-/

@[expose] public section
namespace GraphicMI.Ram.PackCompare
open WordRAM Rank

def clean : Stmt → Bool
  | .seq x y | .cond _ x y => clean x && clean y
  | .loop _ x => clean x
  | .call _ i _ => i != 0
  | .rand _ => false
  | _ => true

variable {σ : Type} {O : Oracle σ} {P p : Program} {s : Stmt}
  {W k : ℕ} {ω : Bits} {st z : State} {ds ds' : σ} {o : Outcome}

theorem transmit (hp : p.HasAt 1 P.procs.tail) (hc : P.procs.all clean)
    (hr : RunsO O W P ω s st ds o z ds' k) (hs : clean s) :
    RunsO O W p ω s st ds o z ds' k ∧ z.pos = st.pos := by
  induction k using Nat.strong_induction_on generalizing s st ds o z ds' with
  | _ k ih =>
    cases s with
    | nop =>
      refine ⟨runsO_nop_iff.mpr (runsO_nop_iff.mp hr),?_⟩
      obtain ⟨_,rfl,_⟩ := runsO_nop_iff.mp hr
      rfl
    | assign r e =>
      refine ⟨runsO_assign_iff.mpr (runsO_assign_iff.mp hr),?_⟩
      obtain ⟨_,_,_,rfl,_⟩ := runsO_assign_iff.mp hr
      rfl
    | store a e =>
      refine ⟨runsO_store_iff.mpr (runsO_store_iff.mp hr),?_⟩
      obtain ⟨_,_,_,_,_,_,rfl,_⟩ := runsO_store_iff.mp hr
      rfl
    | ret e =>
      refine ⟨runsO_ret_iff.mpr (runsO_ret_iff.mp hr),?_⟩
      obtain ⟨_,_,_,rfl,_⟩ := runsO_ret_iff.mp hr
      rfl
    | rand r => cases hs
    | seq x y =>
      have h := Bool.and_eq_true_iff.mp hs
      rcases runsO_seq_iff.mp hr with
        ⟨u,t,h₁,hu,rfl⟩ | ⟨v,d,t,l,h₁,h₂,rfl⟩
      · obtain ⟨h₁',hpos⟩ := ih t (by omega) h₁ h.1
        exact ⟨runsO_seq_iff.mpr (.inl ⟨_,_,h₁',hu,rfl⟩),hpos⟩
      · obtain ⟨h₁',hpos⟩ := ih t (by omega) h₁ h.1
        obtain ⟨h₂',hpos'⟩ := ih l (by omega) h₂ h.2
        exact ⟨runsO_seq_iff.mpr (.inr ⟨_,_,_,_,h₁',h₂',rfl⟩),hpos'.trans hpos⟩
    | cond e x y =>
      have h := Bool.and_eq_true_iff.mp hs
      obtain ⟨v,t,he,h₁,rfl⟩ := runsO_cond_iff.mp hr
      obtain ⟨h₁',hpos⟩ := ih t (by omega) h₁ (by split; exact h.2; exact h.1)
      exact ⟨runsO_cond_iff.mpr ⟨_,_,he,h₁',rfl⟩,hpos⟩
    | loop e x =>
      rcases runsO_loop_iff.mp hr with ⟨he,ho,rfl,hd,hk⟩ |
        ⟨v,u,t,he,hv,h₁,ho,rfl⟩ | ⟨v,a,b,t,l,he,hv,h₁,h₂,rfl⟩
      · exact ⟨runsO_loop_iff.mpr (.inl ⟨he,ho,rfl,hd,hk⟩),rfl⟩
      · obtain ⟨h₁',hpos⟩ := ih t (by omega) h₁ hs
        exact ⟨runsO_loop_iff.mpr (.inr (.inl ⟨_,_,_,he,hv,h₁',ho,rfl⟩)),hpos⟩
      · obtain ⟨h₁',hpos⟩ := ih t (by omega) h₁ hs
        obtain ⟨h₂',hpos'⟩ := ih l (by omega) h₂ hs
        exact ⟨runsO_loop_iff.mpr (.inr (.inr ⟨_,_,_,_,_,he,hv,h₁',h₂',rfl⟩)),hpos'.trans hpos⟩
    | call r f args =>
      cases hO : O.call f with
      | some fn =>
        refine ⟨(runsO_call_oracle_iff hO).mpr ((runsO_call_oracle_iff hO).mp hr),?_⟩
        obtain ⟨_,_,_,_,_,_,rfl,_⟩ := (runsO_call_oracle_iff hO).mp hr
        rfl
      | none =>
        obtain ⟨vs,body,o',a,t,he,hb,h₁,ho,rfl,rfl⟩ := (runsO_call_proc_iff hO).mp hr
        have hclean := List.all_eq_true.mp hc _ (List.mem_of_getElem? hb)
        have hbody : p.procs[f]? = some body := by
          cases f with
          | zero => cases hs
          | succ f =>
            obtain ⟨hpos,hh⟩ := List.getElem?_eq_some_iff.mp hb
            have hlt : f < P.procs.tail.length := by simp; omega
            rw [show f+1 = 1+f by omega,hp f hlt]
            simp [List.getElem_tail,hh]
        obtain ⟨h₁',hpos⟩ := ih t (by omega) h₁ hclean
        exact ⟨(runsO_call_proc_iff hO).mpr ⟨_,_,_,_,_,he,hbody,h₁',ho,rfl,rfl⟩,hpos⟩

def front : Program := ⟨Single.Raw.prog.procs ++ [prepare 7]⟩

theorem front_linked : linked front := Program.hasAt_append_right
  (l₁ := [Single.Raw.main 14 15 16 7 8 10 9]) (Program.hasAt_self _)

theorem front_clean : front.procs.all clean := by decide

theorem single_clean : Single.Raw.prog.procs.all clean := by decide

end GraphicMI.Ram.PackCompare
