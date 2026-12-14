module

public import GraphicMI.Ram.PackingRootArgs

/-! Arithmetic for the fifty arguments of the scaled trial. All packed
layout expressions stay within the word bound even when there are no
surviving labels. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM TrialSetup TrialDraw Normalize
open Child (graph vertices)
open Raw (Addr)

variable {m n r N b A W k l c env ans dst : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {x : Addr} {st : State}

set_option maxHeartbeats 2400000
set_option maxRecDepth 3800

theorem evaluate (hr : Regs m (live G H).card N b A k l env ans dst x st)
    (ht : Header G H x N b A k l st) (hw : 36 < 2^W) (hlim : scaledRounds N b A < 2^W)
    (hs : (callAddr x m (live G H).card N b A).start < 2^W) :
    evalArgs W st Arg.call = some (sampleArgs G H x N b A k l) ∧
    Arg.out.eval W st = some (callAddr x m (live G H).card N b A).out := by
  let c := (live G H).card
  have he : x.base+36*m+41*c+Sampling.rounds N b A+23 < 2^W := by rwa [next] at hs
  have hM := Expr.eval_reg_of_eq (w := W) (show st.regs 0 = m by rw [hr]; rfl)
  have hC := Expr.eval_reg_of_eq (w := W) (show st.regs 16 = c by rw [hr]; rfl)
  have hB := Expr.eval_reg_of_eq (w := W) (show st.regs 7 = x.base by rw [hr]; rfl)
  have cn {k : ℕ} (hk : k ≤ 36) := Expr.eval_const (st := st) (hk.trans_lt hw)
  have c₀ := cn (by decide : 0 ≤ 36)
  have c₁ := cn (by decide : 1 ≤ 36)
  have c₂ := cn (by decide : 2 ≤ 36)
  have h₂ := Expr.eval_mul c₂ hM (by omega)
  have hwork : Arg.work.eval W st = some (work x) :=
    Expr.eval_add hB (cn (by decide)) (by omega)
  have hlabels : Arg.labels.eval W st = some (work x+2+m) :=
    Expr.eval_add (Expr.eval_add hwork c₂ (by unfold work; omega)) hM (by unfold work; omega)
  have hl : Arg.left.eval W st = some (left (work x) m) :=
    Expr.eval_add hlabels hM (by unfold work; omega)
  have h₂' := Expr.eval_add (Expr.eval_mul (cn (by decide : 17 ≤ 36)) hM (by omega)) c₁ (by omega)
  have hright : Arg.right.eval W st = some (right (work x) m) :=
    Expr.eval_add hl h₂' (by unfold left work; omega)
  have hlr : Arg.rank.eval W st = some (left (work x) m+2*m) :=
    Expr.eval_add hl h₂ (by unfold left work; omega)
  have hrr : Arg.rank'.eval W st = some (right (work x) m+2*m) :=
    Expr.eval_add hright h₂ (by unfold right left work; omega)
  have hseed : Arg.seed.eval W st = some (seed x m) :=
    Expr.eval_add hwork
      (Expr.eval_add (Expr.eval_mul (cn (by decide : 36 ≤ 36)) hM (by omega))
        (cn (by decide : 4 ≤ 36)) (by omega)) (by unfold work Normalize.space; omega)
  have row (i : ℕ) (hi : i < 11) :
      (Arg.dim i).eval W st = some ((TrialParams.output N b A k l)[i]'(by
        simpa [TrialParams.output] using hi)) :=
    Expr.eval_load_of_eq (Expr.eval_add hB (cn (by omega)) (by omega)) (ht.row.row i (by simpa [TrialParams.output] using hi))
  have hcount : Arg.count.eval W st = some (scaledRounds N b A-1) := Expr.eval_sub (row 4 (by decide)) c₁ hlim
  have hdraws : Arg.draws.eval W st = some (Sampling.rounds N b A) := by
    unfold Sampling.rounds at he ⊢
    exact Expr.eval_add hcount c₁ (by omega)
  have hseed' := Expr.eval_add hseed hC (by unfold seed work Normalize.space; omega)
  have hmask : Arg.mask.eval W st = some (seed x m+c+Sampling.rounds N b A) :=
    Expr.eval_add hseed' hdraws (by unfold seed work Normalize.space; omega)
  have hmask' := Expr.eval_add hmask hC (by unfold seed work Normalize.space; omega)
  have hdst : Arg.dst.eval W st = some (seed x m+c+Sampling.rounds N b A+c+c) :=
    Expr.eval_add hmask' hC (by unfold seed work Normalize.space; omega)
  have hdst' := Expr.eval_add hdst hC (by unfold seed work Normalize.space; omega)
  have htmp : Arg.tmp.eval W st = some (seed x m + pairSpace c (Sampling.rounds N b A)) :=
    Expr.eval_add hseed
      (Expr.eval_add (Expr.eval_mul (cn (by decide : 5 ≤ 36)) hC (by omega)) hdraws (by omega))
      (by unfold seed work Normalize.space pairSpace; omega)
  have hout : Arg.out.eval W st = some (seed x m + pairSpace c (Sampling.rounds N b A)+1) :=
    Expr.eval_add htmp c₁ (by unfold seed work Normalize.space pairSpace; omega)
  have hchunk : Arg.chunk.eval W st = some (Child.space c) :=
    Expr.eval_add (Expr.eval_mul (cn (by decide : 18 ≤ 36)) hC (by omega)) c₂ (by omega)
  have hstart : Arg.start.eval W st = some (callAddr x m c N b A).start :=
    Expr.eval_add hout (Expr.eval_add (Expr.eval_add c₂ hchunk (by unfold Child.space; omega))
      hchunk (by unfold Child.space; omega)) hs
  have hlm := Expr.eval_add hlr c₁ (by unfold left work; omega)
  have hrm := Expr.eval_add hrr c₁ (by unfold right left work; omega)
  have hlv := Expr.eval_add hlm hC (by unfold left work; omega)
  have hrv := Expr.eval_add hrm hC (by unfold right left work; omega)
  have hld := Expr.eval_add hl hC (by unfold left work; omega)
  have hrd := Expr.eval_add hright hC (by unfold right left work; omega)
  have hmod : (Arg.dim 11).eval W st = some (modulus (scaledAlphabet k l N)) :=
    Expr.eval_load_of_eq (Expr.eval_add hB (cn (by decide)) (by omega)) ht.mod
  have hs' := Expr.eval_reg_of_eq (w := W) (show st.regs 5 = x.sg by rw [hr]; rfl)
  have hz := Expr.eval_reg_of_eq (w := W) (show st.regs 6 = x.sz by rw [hr]; rfl)
  have hN := Expr.eval_reg_of_eq (w := W) (show st.regs 8 = N by rw [hr]; rfl)
  have hk := Expr.eval_reg_of_eq (w := W) (show st.regs 11 = k by rw [hr]; rfl)
  have hj := Expr.eval_reg_of_eq (w := W) (show st.regs 12 = l by rw [hr]; rfl)
  have hn := Expr.eval_load_of_eq hwork ht.left
  have hn' := Expr.eval_load_of_eq (Expr.eval_add hwork c₁ (by unfold work; omega)) ht.right
  refine ⟨?_,hout⟩
  simp only [Arg.call,Arg.setup,Arg.solve,List.cons_append,List.nil_append,evalArgs,hC,
    hN,c₁,c₀,hs',hz,hlabels,hseed,hlm,hrm,hmask,hdst,hmod,hseed',hn,hn',hk,hj,
    Expr.eval_load_of_eq hB (ht.row.row 0 (by simp [TrialParams.output])),
    Expr.eval_load_of_eq hlr ht.rank,Expr.eval_load_of_eq hrr ht.rank',hl,hld,hlv,hright,hrd,
    hmask',hrv,hdst',hstart,hcount,htmp,hout,row 1 (by decide),row 2 (by decide),row 5 (by decide),
    row 6 (by decide),row 7 (by decide),row 8 (by decide),row 9 (by decide),row 10 (by decide)]
  rfl

end GraphicMI.Ram.PackingRoot
