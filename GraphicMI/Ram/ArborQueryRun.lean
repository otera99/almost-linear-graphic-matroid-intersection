module

public import GraphicMI.Ram.ArborQueryFrame
public import GraphicMI.Ram.ArborUniform

/-! A callable maximum-packing query on all budgets from zero to m.
The flag is tested before any descriptor is dereferenced. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Fresh.Driver Sampling
open ColorPublisher (field)
open scoped ENNReal

set_option maxHeartbeats 1900000

variable {m n k N b w f T R pack : ℕ} {p : Program}
    (G : LGraph (Fin n) (Fin m)) (hp : p.HasAt f (queryCode f pack))
    (hR : 8 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ w) (hm : 2*m ≤ N) (hN : 8 ≤ N)

include hp hR hw hm hN in
theorem quick_query (Y : G.Packed k) (hY : field (PackTrial.assign (some Y)) = column G k)
    (cost : Cost) (hk : k ≤ m) (hs : k < 2) :
    Query G p f w N b R k (constant Y) cost T := by
  intro j u q x σ Z hj hx _ hr
  rw [constant_read] at hr
  cases hr
  obtain ⟨_,hsize,hfr,hc⟩ := query_room hR hw hm hN hk hj hx
  have hu : (inside x m).base < 2^w := by omega
  obtain ⟨h₀,hquick,_⟩ := query_parts hp
  apply Fresh.Driver.call h₀
  intro st hf ω hword hreg ho hσ
  obtain ⟨he,he',_⟩ := query_eval hreg hsize hc
  rw [ite_eq_left hs] at he
  rw [start_quick G hu] at ho
  obtain ⟨z,t,y,hz,ht,hpos,hregs,hy,hpost⟩ :=
    Call.frame (quick_call G hquick hu hc (σ := σ))
      (Flat.mul (Flat.list _ _) (Flat.free _ _)) _ 11 hword he' ho hσ
  subst y
  have hret : Runs w p ω (.ret (.reg 11)) z (.returned (inside x m).base) z 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hregs,inside],rfl,rfl,rfl⟩
  have hrun : Runs w p ω (quickBody (f+1)) st (.returned (inside x m).base) z (t+2+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,hz,hret,rfl⟩)
  refine ⟨z,_,(inside x m).base,runs_cond_iff.mpr ⟨_,_,he,hrun,rfl⟩,
    ?_,hpos,⟨by change x.base+m+1 ≤ x.base+(m+1); omega,hu,hfr⟩,?_⟩
  · have ht' : t ≤ 30*m+100+1+argsSize quickArgs := by exact_mod_cast ht
    have hh : check.size + argsSize quickArgs ≤ 20 := by decide
    refine le_trans ?_ (self_le_add_left _ _)
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr (by unfold queryTime; omega)
  · rw [← end_quick G Y hY]
    exact hpost

include hp hR hw hm hN in
theorem deep_query {Q : Attempt (G.Packed k)} {bill : Cost}
    (ht : PackTrial.Trial G (fun _ => 1) p pack w N b 1 R k Q bill T)
    (hk : k ≤ m) (hs : 2 ≤ k) :
    Query G p f w N b R k Q bill T := by
  intro j u q x σ Z hj hx _ hr
  obtain ⟨hstart,hsize,_,hc⟩ := query_room hR hw hm hN hk hj hx
  have hu : (inside x m).base < 2^w := by omega
  obtain ⟨h₀,_,hguard⟩ := query_parts hp
  apply Fresh.Driver.call h₀
  intro st hf ω hword hreg ho hσ
  obtain ⟨he,_,he'⟩ := query_eval hreg hsize hc
  rw [ite_eq_right (not_lt.mpr hs)] at he
  rw [start_deep G hu] at ho
  obtain ⟨_,hpre,join⟩ := ho.split (pack_flat G)
  obtain ⟨v,t,last,hv,hcost,hpos,hregs,hlo,hhi,hfr,hpost⟩ :=
    ht (j := j+1) 11 hj hstart hword he' hpre (ω := ω) (by rw [hσ]; exact hr)
  rw [hσ] at hcost
  have hmem := join hpost
  rw [after_deep G Z] at hmem
  obtain ⟨_,hg,join'⟩ := hmem.split (publish_flat G Z)
  have hb : x.base+1 < 2^w := by change x.base+(m+1) < 2^w at hu; omega
  obtain ⟨z,r,hz,hpos',hregs',ht',hpost'⟩ :=
    PackTrial.publish_run ω Z hguard hc hb hsize (hv.wordsOk hword).1
      (publish_eval hreg hregs hsize) hg 12
  have hret : Runs w p ω (.ret (.reg 11)) z (.returned last) z 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hregs',hregs],rfl,rfl,rfl⟩
  have hrun : Runs w p ω (deepBody (f+3) pack) st (.returned last) z (t+(r+2+1)+1) :=
    runs_seq_iff.mpr (.inr ⟨_,_,_,hv,runs_seq_iff.mpr (.inr ⟨_,_,_,hz,hret,rfl⟩),rfl⟩)
  have hout := join' hpost'
  rw [end_deep] at hout
  refine ⟨z,_,last,runs_cond_iff.mpr ⟨_,_,he,hrun,rfl⟩,deep_time hk hcost ht',hpos'.trans hpos,
    ⟨?_,hhi,hfr⟩,Raw.discard hout (query_flat G Z)⟩
  change x.base+(m+1) < last at hlo
  omega

theorem query_meets {Q : ∀ k, Attempt (G.Packed k)} {bill : ℕ → Cost}
    (hp : p.HasAt f (queryCode f pack))
    (ht : ∀ k, 2 ≤ k → k ≤ m →
      PackTrial.Trial G (fun _ => 1) p pack w N (b+2) 1 R k (Q k) (bill k) T)
    (h₀ : Q 0 = constant (empty G)) (h₁ : Q 1 = constant (unit G))
    (hR : 8 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ w) (hm : 2*m ≤ N) (hN : 8 ≤ N) :
    ∀ k ≤ m, Query G p f w N (b+2) R k (Q k) (bill k) T := by
  intro k hk
  match k with
  | 0 =>
    rw [h₀]
    intro j u q x σ Z hj
    exact quick_query G hp hR hw hm hN _ (empty_eq G) _ hk (by decide) hj
  | 1 =>
    rw [h₁]
    intro j u q x σ Z hj
    exact quick_query G hp hR hw hm hN _ (unit_eq G) _ hk (by decide) hj
  | k+2 =>
    intro j u q x σ Z hj
    exact deep_query G hp hR hw hm hN (ht _ (by omega) hk) hk (by omega) hj

end GraphicMI.Ram.ArborTrial
