module

public import GraphicMI.Ram.PackingRootEnter
public import GraphicMI.Ram.PackingRootEval
public import GraphicMI.Ram.FreshVerifyPair

/-! The root program sends one compact pair of graphs to the sampled
solver, then calls the verifier on its two child packets. The return
value is the updated arena frontier, also on rejection. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup Normalize Fresh.Driver
open Raw (Addr Src)
open scoped ENNReal

def body (launchP sampleP verifyP : ℕ) : Stmt :=
  .seq (.call 16 launchP Arg.entry) (.seq (.call 17 sampleP Arg.call)
    (.seq (.call 18 verifyP Arg.verify) (.ret (.reg 18))))

def code (verifyP sampleP f : ℕ) :=
  [body (f+1) sampleP verifyP] ++ launchCode (f+1)

@[simp] theorem code_length (verifyP sampleP f : ℕ) : (code verifyP sampleP f).length = 25 := rfl

variable {m n r N b A W k l env ans dst last f u v : ℕ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)} {p : Program}
    {x : Addr} {st z : State}

theorem links (hp : p.HasAt f (code v u f)) :
    p.procs[f]? = some (body (f+1) u v) ∧ p.HasAt (f+1) (launchCode (f+1)) :=
  ⟨hp.head,tail_at hp⟩

def verifyArgs (m c N b A k l env ans dst last : ℕ) (x : Addr) :=
  [env,0,c,k,l,(callAddr x m c N b A).out,last,ans,dst]

set_option maxHeartbeats 1300000 in
theorem verify_eval (hr : Regs m (live G H).card N b A k l env ans dst x st)
    (ht : Raw.View (header G H x N b A k l) z)
    (hz : z.regs = Function.update st.regs 17 last)
    (hw : 36 < 2^W) (hlim : scaledRounds N b A < 2^W)
    (hs : (callAddr x m (live G H).card N b A).start < 2^W) :
    evalArgs W z Arg.verify = some (verifyArgs m (live G H).card N b A k l env ans dst last x) := by
  let y := {z with regs := st.regs}
  have hu : Raw.View (header G H x N b A k l) y := ht
  have he : Arg.out.eval W z = Arg.out.eval W y := by
    cases z
    simp only at hz
    subst_vars
    rfl
  have hout := he.trans (evaluate (st := y) hr (read_header hu) hw hlim hs).2
  simp only [Arg.verify,evalArgs,Expr.eval_reg,Expr.eval_const (show 0 < 2^W by omega),hout,hz]
  rw [hr]
  rfl

theorem glue {a b c q r t last : ℕ} {ω : Bits} {y w : State}
    (h₁ : Runs W p ω (.call 16 (f+1) Arg.entry) st .normal z a)
    (h₂ : Runs W p ω (.call 17 u Arg.call) z .normal y b)
    (h₃ : Runs W p ω (.call 18 v Arg.verify) y .normal w c)
    (hr : w.regs = Function.update y.regs 18 last)
    (hp : z.pos = st.pos) (hp' : y.pos = z.pos+q) (hp'' : w.pos = y.pos+r)
    (ht : t = q+r) :
    Runs W p ω (body (f+1) u v) st (.returned last) w (a+(b+(c+2+1)+1)+1) ∧ w.pos = st.pos+t := by
  have hret : Runs W p ω (.ret (.reg 18)) w (.returned last) w 2 := by
    refine runs_ret_iff.mpr ⟨last,?_,rfl,rfl,rfl⟩
    simp [Expr.eval,hr]
  exact ⟨runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,
    runs_seq_iff.mpr (.inr ⟨_,_,_,h₃,hret,rfl⟩),rfl⟩),rfl⟩),by omega⟩

end GraphicMI.Ram.PackingRoot
