module

public import GraphicMI.Ram.FreshWorker

/-! Reading child headers before either recursive call. -/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep TrialSetup
open scoped ENNReal

variable {w f workerP : ℕ} {p : Program} {σ : Bits}
    {P L R U : Assn} {env mode m k l out n r c d base ans dst : ℕ}
    {q h : ℕ} {T : ℝ≥0∞} {post : ℕ → Assn}

def Has (P : Assn) (a v : ℕ) := ∃ Q, P = (a ↦ v) * Q

theorem Has.left {a v : ℕ} (h : Has P a v) (R : Assn) : Has (P * R) a v := by
  obtain ⟨Q,rfl⟩ := h
  exact ⟨Q*R,mul_assoc _ _ _⟩

theorem Has.right {a v : ℕ} (h : Has P a v) (R : Assn) : Has (R * P) a v := by
  rw [mul_comm]
  exact h.left _

theorem Has.load {a v : ℕ} {st : State} {hf : Heap}
    (h : Has P a v) (ho : Owned w hf P st) : st.mem a = v := by
  obtain ⟨Q,rfl⟩ := h
  exact cell ho

theorem has (a v : ℕ) : Has (a ↦ v) a v := ⟨1,(mul_one _).symm⟩

theorem work_left {a v : ℕ} (h : Has L a v) : Has (work w P L R base ans dst k l) a v :=
  ((((h.right _).left _).left _).left _).left _

theorem work_right {a v : ℕ} (h : Has R a v) : Has (work w P L R base ans dst k l) a v :=
  (((h.right _).left _).left _).left _

def header (out n r : ℕ) := (out ↦ n) * (out+1 ↦ r)
def second (out m : ℕ) := out+2+Child.space m

theorem arguments {st : State}
    (hg : st.regs = argRegs [env,mode,m,k,l,out,base,ans,dst])
    (hw : 18 < 2^w) (ho : out+Child.bothSpace m < 2^w) (hd : dst+2*k < 2^w)
    (hn : st.mem out = n) (hr : st.mem (out+1) = r)
    (hc : st.mem (out+2+3*m) = c) (hf : st.mem (second out m+3*m) = d) :
    evalArgs w st workerArgs = some (expanded env mode m k l (out+2) (second out m)
      n r c d base ans dst) := by
  have hout : (Expr.reg 5).eval w st = some out := Expr.eval_reg_of_eq (by rw [hg]; rfl)
  have hm : (Expr.reg 2).eval w st = some m := Expr.eval_reg_of_eq (by rw [hg]; rfl)
  have hk : (Expr.reg 3).eval w st = some k := Expr.eval_reg_of_eq (by rw [hg]; rfl)
  have hdst : (Expr.reg 8).eval w st = some dst := Expr.eval_reg_of_eq (by rw [hg]; rfl)
  unfold second Child.space at hf ⊢
  unfold Child.bothSpace Child.space at ho
  have h₁ := Expr.eval_add hout (Expr.eval_const (by omega : 2 < 2^w)) (by omega)
  have h₂ := Expr.eval_add h₁ (Expr.eval_add (Expr.eval_mul (Expr.eval_const hw) hm (by omega))
    (Expr.eval_const (by omega : 2 < 2^w)) (by omega)) (by omega)
  have h₃ := Expr.eval_mul (Expr.eval_const (by omega : 3 < 2^w)) hm (by omega)
  unfold workerArgs expanded
  iterate 5 refine evalArgs_cons (Expr.eval_reg_of_eq (by rw [hg]; rfl)) ?_
  refine evalArgs_cons h₁ (evalArgs_cons h₂ (evalArgs_cons (Expr.eval_load_of_eq hout hn) ?_))
  refine evalArgs_cons (Expr.eval_load_of_eq
    (Expr.eval_add hout (Expr.eval_const (by omega : 1 < 2^w)) (by omega)) hr) ?_
  refine evalArgs_cons (Expr.eval_load_of_eq (Expr.eval_add h₁ h₃ (by omega)) hc) ?_
  refine evalArgs_cons (Expr.eval_load_of_eq (Expr.eval_add h₂ h₃ (by omega)) hf) ?_
  iterate 3 refine evalArgs_cons (Expr.eval_reg_of_eq (by rw [hg]; rfl)) ?_
  exact evalArgs_cons (Expr.eval_add hdst
    (Expr.eval_mul (Expr.eval_const (by omega : 2 < 2^w)) hk (by omega)) hd) rfl

set_option maxHeartbeats 900000 in
theorem verify_call (hp : p.procs[f]? = some (verify workerP))
    (hw : 18 < 2^w) (ho : out+Child.bothSpace m < 2^w) (hd : dst+2*k < 2^w)
    (hl : Has L (out+2+3*m) c) (hr : Has R (second out m+3*m) d)
    (hc : Call w p workerP (expanded env mode m k l (out+2) (second out m)
      n r c d base ans dst) σ q T (work w P L R base ans dst k l) (· ≤ h) post) :
    Call w p f [env,mode,m,k,l,out,base,ans,dst] σ q (T+80)
      (work w P L R base ans dst k l * header out n r) (· ≤ h) post := by
  apply call hp
  intro st hf ω hst hreg hown hσ
  have ha := drop hown (Flat.mul (Flat.cell _ _) (Flat.cell _ _))
  have hn : st.mem out = n := (((has out n).left (out+1 ↦ r)).right _).load hown
  have hs : st.mem (out+1) = r := (((has (out+1) r).right (out ↦ n)).right _).load hown
  have hv := arguments hreg hw ho hd hn hs ((work_left hl).load ha) ((work_right hr).load ha)
  obtain ⟨z,t,y,hz,ht,hend,hret,hpost⟩ := return_call hc 9 hst hv ha hσ
  exact ⟨z,t,y,hz,ht.trans (add_le_add_right (by exact_mod_cast (by decide : argsSize workerArgs+4 ≤ 80)) _),
    hend,hret,hpost⟩

end GraphicMI.Ram.Fresh.Driver
