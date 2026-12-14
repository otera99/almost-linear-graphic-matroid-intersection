module

public import GraphicMI.Ram.EulerCursor

/-! The fixed-length RAM walk on adjacency stacks, one mark per arc. -/

@[expose] public section
namespace GraphicMI.Ram.Euler
open MaxFlow.Euler MaxFlow.Euler.Indexed WordRAM.Sep

variable {V A : Type*} [DecidableEq V] [DecidableEq A] {n m w : ℕ}
  (ev : V ≃ Fin n) (ea : A ≃ Fin m) (tail head : A → V) (g : A → ℕ)

def stage (i : ℕ) :=
  walk tail head i (init tail head g (indices ev) (indices ea))

theorem stage_next (i : ℕ) :
    stage ev ea tail head g (i+1) = step tail head (stage ev ea tail head g i) := by
  unfold stage
  generalize init tail head g (indices ev) (indices ea) = s
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (step tail head s)

theorem stage_ready (s : List ℕ) (hs : s.length = 2*m) (i : ℕ) :
    Ready ev ea (next ea tail head g s m) (stage ev ea tail head g i) := by
  induction i with
  | zero =>
    rw [next,suffix_all,stage,walk,init]
    refine ⟨by simp [pos,length_indices],chain_links ea tail head g s hs ?_,by simp [hs]⟩
    exact (List.nodup_finRange m).map ea.symm.injective
  | succ i ih =>
    rw [stage_next]
    exact ih.advance tail head

theorem initial :
    let s := stage ev ea tail head g 0
    pos n s = 0 ∧ cursor ev s = 0 ∧ heads ev ea s.adj = stack ev ea tail head g m ∧
    marks ea s.mark = List.replicate m 0 := by
  simp only [stage,walk,init,pos,length_indices,Nat.sub_self,cursor,stack,suffix_all]
  exact ⟨trivial,rfl,trivial,table_const ea 0⟩

theorem final_marks :
    marks ea (stage ev ea tail head g (n+2*m)).mark =
      marks ea (get ea (flags ev ea tail head g)) := by
  rw [flags_eq,orient,length_indices,length_indices]
  rfl

open WordRAM

wram_def traverse (n,m,src,dst,hs,ln,mk) {
  a := 0
  b := 0
  for i in 0 .. n+2*m {
    if a < n {
      d := mem[hs+b]
      if d {
        mem[hs+b] := mem[ln+(d-1)]
        j := (d-1)/2
        if mem[mk+j] == 0 {
          mem[mk+j] := (d-1)%2+1
          if (d-1)%2 {
            b := mem[src+j]
          } else {
            b := mem[dst+j]
          }
        }
      } else {
        a := a+1
        b := a
      }
    }
  }
  return 0
}

def traverseSpec (s : List ℕ) : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (hs : ℕ) (ln : ℕ) (mk : ℕ),
    ⌜args = [n,m,src,dst,hs,ln,mk]⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list hs (stack ev ea tail head g m) * Assn.list ln (next ea tail head g s m) *
      Assn.list mk (List.replicate m 0)
  post _ args r := ⨆ (src : ℕ) (dst : ℕ) (hs : ℕ) (ln : ℕ) (mk : ℕ),
    ⌜args = [n,m,src,dst,hs,ln,mk] ∧ r=0⌝ *
      Assn.list src (endpoints ev ea tail) * Assn.list dst (endpoints ev ea head) *
      Assn.list hs (heads ev ea (stage ev ea tail head g (n+2*m)).adj) *
      Assn.list ln (next ea tail head g s m) * Assn.list mk (marks ea (get ea (flags ev ea tail head g)))

set_option maxHeartbeats 2400000 in
theorem traverse_meets {p : Program} {f : ℕ} (hp : p.procs[f]? = some traverse)
    (hw : 2 < 2^w) (hm : n+2*m < 2^w) (s : List ℕ) (hsz : s.length = 2*m) :
    Meets w p f ((traverseSpec ev ea tail head g s).withCost fun _ _ => 140*(n+2*m)+40) := by
  have hsrc := endpoints_length ev ea tail
  have hdst := endpoints_length ev ea head
  have hflow := next_len ea tail head g s m
  obtain ⟨hpos,hcursor,hheads,hmarks⟩ := initial ev ea tail head g
  sep_enter
  iterate 2 sep_step
  sep_for (fun i (u : ℕ × ℕ) =>
    ⟨[n,m,src,dst,hs,ln,mk,pos n (stage ev ea tail head g i),cursor ev (stage ev ea tail head g i),
        i,u.1,u.2],i ≤ n+2*m,120*(n+2*m-i)+6,
      [Assn.list src (endpoints ev ea tail),Assn.list dst (endpoints ev ea head),
       Assn.list hs (heads ev ea (stage ev ea tail head g i).adj),
       Assn.list ln (next ea tail head g s m),
       Assn.list mk (marks ea (stage ev ea tail head g i).mark)]⟩) with ⟨d₀,j₀⟩
  · have h := stage_ready ev ea tail head g s hsz i
    have ht := stage_next ev ea tail head g i
    have hh := heads_length ev ea (stage ev ea tail head g i).adj
    have hl := marks_length ea (stage ev ea tail head g i).mark
    sep_step
    · have ha : pos n (stage ev ea tail head g i) < n := by omega
      have hb := h.current ha
      iterate 2 sep_step
      · subst d
        obtain ⟨⟨e,c⟩,he,hp',hj,hk,hpos',hset,hnew,hold⟩ := step_pop tail head h ha (by omega)
        rw [List.getD_eq_getElem _ _ hp'] at hset
        have hm' := marks_get ea (stage ev ea tail head g i).mark e
        have hs' := table_get ea (fun e => (ev (tail e)).val) e
        have hd' := table_get ea (fun e => (ev (head e)).val) e
        dsimp only at hj hk hnew hold
        simp only [← hj] at hm'
        iterate 3 sep_step
        · subst j
          have heq : (stage ev ea tail head g i).mark e = none := by
            cases hh' : (stage ev ea tail head g i).mark e with
            | none => rfl
            | some b => rw [hh',encode] at hm'; omega
          obtain ⟨hv,hv'⟩ := hnew heq
          iterate 2 sep_step
          · have hc : c = true := by cases c <;> simp only [Bool.toNat_false,Bool.toNat_true] at hk <;> first | rfl | omega
            subst c
            simp only [MaxFlow.Euler.dst,ite_true,Bool.toNat_true] at hv hv' hk
            sep_run
            all_goals simp only [endpoints,ht,hv,hj,hk,hv',hset,table_get]
          · have hc : c = false := by cases c <;> simp only [Bool.toNat_false,Bool.toNat_true] at hk <;> first | rfl | omega
            subst c
            simp only [MaxFlow.Euler.dst,Bool.false_eq_true,ite_false,Bool.toNat_false] at hv hv' hk
            sep_run
            all_goals simp only [endpoints,ht,hv,hj,hk,hv',hset,table_get]
        · subst j
          obtain ⟨hv,hv'⟩ := hold (by intro heq; rw [heq,encode] at hm'; omega)
          sep_run
          simp only [ht,hset]
      · subst d
        obtain ⟨ha',hb',he,hm⟩ := step_empty tail head h ha (by omega)
        sep_run
    · have hid := step_idle tail head h (by omega)
      sep_run
  · have hf := final_marks ev ea tail head g
    sep_run

end GraphicMI.Ram.Euler
