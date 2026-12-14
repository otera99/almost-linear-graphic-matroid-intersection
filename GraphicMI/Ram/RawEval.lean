module

public import GraphicMI.Ram.RawExpressions

/-! Evaluation of the 42 trial arguments and the final publication
arguments. All sums and products are checked before conversion to words. -/

@[expose] public section
namespace GraphicMI.Ram.Raw

open WordRAM TrialSetup TrialDraw CentroidRoots Normalize
open Child (graph vertices)

variable {m n r N b A W : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {x : Addr} {st : State}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3500 in
theorem evaluate (hr : Regs m (live G H).card N b A x st)
    (ht : Header G H x N b A st) (hw : 36 < 2^W) (hlim : trialRounds N b A < 2^W)
    (hs : (x.call m (live G H).card N b A).start < 2^W) :
    evalArgs W st Arg.call = some (sampleArgs G H x N b A) ∧
    evalArgs W st Arg.finish = some (finalArgs m (live G H).card N b A x) := by
  let c := (live G H).card
  have hc : c ≤ m := live_le G H
  have he : x.base+41*m+8*c+ordinaryCount N b A+17 < 2^W := by rwa [Addr.next] at hs
  have hM := Expr.eval_reg_of_eq (w := W) hr.edges
  have hC := Expr.eval_reg_of_eq (w := W) hr.count
  have hB := Expr.eval_reg_of_eq (w := W) hr.base
  have cn {k : ℕ} (hk : k ≤ 36) := Expr.eval_const (st := st) (hk.trans_lt hw)
  have c₁ := cn (by decide : 1 ≤ 36)
  have c₂ := cn (by decide : 2 ≤ 36)
  have c₃ := cn (by decide : 3 ≤ 36)
  have h₂ := Expr.eval_mul c₂ hM (by omega)
  have h₃ := Expr.eval_mul c₃ hM (by omega)
  have hhdr : Arg.hdr.eval W st = some (x.hdr m) :=
    Expr.eval_add (Expr.eval_add hB c₁ (by omega)) h₃ (by omega)
  have hwork : Arg.work.eval W st = some (x.work m) :=
    Expr.eval_add hhdr (cn (by decide)) (by unfold Addr.hdr; omega)
  have hk : Arg.keep.eval W st = some (x.work m+2) :=
    Expr.eval_add hwork c₂ (by unfold Addr.work Addr.hdr; omega)
  have hlabels : Arg.labels.eval W st = some (x.work m+2+m) :=
    Expr.eval_add hk hM (by unfold Addr.work Addr.hdr; omega)
  have hl : Arg.left.eval W st = some (left (x.work m) m) :=
    Expr.eval_add hlabels hM (by unfold Addr.work Addr.hdr; omega)
  have h₂' := Expr.eval_add (Expr.eval_mul (cn (by decide : 17 ≤ 36)) hM (by omega)) c₁ (by omega)
  have hright : Arg.right.eval W st = some (right (x.work m) m) :=
    Expr.eval_add hl h₂' (by unfold left Addr.work Addr.hdr; omega)
  have hlr : Arg.rank.eval W st = some (left (x.work m) m+2*m) :=
    Expr.eval_add hl h₂ (by unfold left Addr.work Addr.hdr; omega)
  have hrr : Arg.rank'.eval W st = some (right (x.work m) m+2*m) :=
    Expr.eval_add hright h₂ (by unfold right left Addr.work Addr.hdr; omega)
  have hcost : Arg.costs.eval W st = some (x.work m+Normalize.space m) :=
    Expr.eval_add hwork
      (Expr.eval_add (Expr.eval_mul (cn (by decide : 36 ≤ 36)) hM (by omega))
        (cn (by decide : 4 ≤ 36)) (by omega)) (by unfold Addr.work Addr.hdr Normalize.space; omega)
  have hseed : Arg.seed.eval W st = some (x.seed m) :=
    Expr.eval_add hcost h₂ (by unfold Addr.work Addr.hdr Normalize.space; omega)
  have hK := Expr.eval_load_of_eq (Expr.eval_add hhdr c₁ (by unfold Addr.hdr; omega)) ht.classes
  have hR := Expr.eval_load_of_eq (Expr.eval_add hhdr c₂ (by unfold Addr.hdr; omega)) ht.range
  have hT := Expr.eval_load_of_eq (Expr.eval_add hhdr c₃ (by unfold Addr.hdr; omega)) ht.count
  have hcount : Arg.count.eval W st = some (trialRounds N b A-1) := Expr.eval_sub hT c₁ hlim
  have hdraws : Arg.draws.eval W st = some (ordinaryCount N b A) := by
    unfold ordinaryCount at he ⊢
    exact Expr.eval_mul (Expr.eval_add hcount c₁ (by omega)) c₂ (by omega)
  have hseed' := Expr.eval_add hseed hC (by unfold Addr.seed Addr.work Addr.hdr Normalize.space; omega)
  have hmask : Arg.mask.eval W st = some (x.seed m+c+ordinaryCount N b A) :=
    Expr.eval_add hseed' hdraws (by unfold Addr.seed Addr.work Addr.hdr Normalize.space; omega)
  have hmask' := Expr.eval_add hmask hC (by unfold Addr.seed Addr.work Addr.hdr Normalize.space; omega)
  have hdst : Arg.dst.eval W st = some (x.seed m+c+ordinaryCount N b A+c+c) :=
    Expr.eval_add hmask' hC (by unfold Addr.seed Addr.work Addr.hdr Normalize.space; omega)
  have hdst' := Expr.eval_add hdst hC (by unfold Addr.seed Addr.work Addr.hdr Normalize.space; omega)
  have htmp : Arg.tmp.eval W st = some (x.seed m + pairSpace c (ordinaryCount N b A)) :=
    Expr.eval_add hseed
      (Expr.eval_add (Expr.eval_mul (cn (by decide : 5 ≤ 36)) hC (by omega)) hdraws (by omega))
      (by unfold Addr.seed Addr.work Addr.hdr Normalize.space pairSpace; omega)
  have hout : Arg.out.eval W st = some (x.seed m + pairSpace c (ordinaryCount N b A)+1) :=
    Expr.eval_add htmp c₁ (by unfold Addr.seed Addr.work Addr.hdr Normalize.space pairSpace; omega)
  have hstart : Arg.start.eval W st = some (x.call m c N b A).start :=
    Expr.eval_add hout (Expr.eval_mul c₃ hC (by omega)) hs
  have hlm := Expr.eval_add hlr c₁ (by unfold left Addr.work Addr.hdr; omega)
  have hrm := Expr.eval_add hrr c₁ (by unfold right left Addr.work Addr.hdr; omega)
  have hlv := Expr.eval_add hlm hC (by unfold left Addr.work Addr.hdr; omega)
  have hrv := Expr.eval_add hrm hC (by unfold right left Addr.work Addr.hdr; omega)
  have hld := Expr.eval_add hl hC (by unfold left Addr.work Addr.hdr; omega)
  have hrd := Expr.eval_add hright hC (by unfold right left Addr.work Addr.hdr; omega)
  have hc' := Expr.eval_add hcost hC (by unfold Normalize.space Addr.work Addr.hdr; omega)
  have hs' := Expr.eval_reg_of_eq (w := W) hr.sign
  have hz := Expr.eval_reg_of_eq (w := W) hr.mag
  have ha := Expr.eval_reg_of_eq (w := W) hr.bound
  constructor
  · have hn := Expr.eval_load_of_eq hwork ht.left
    have hn' := Expr.eval_load_of_eq
      (Expr.eval_add hwork c₁ (by unfold Addr.work Addr.hdr; omega)) ht.right
    simp only [Arg.call,Arg.setup,Arg.solve,List.cons_append,List.nil_append,evalArgs,hC,
      Expr.eval_reg_of_eq (w := W) hr.size,hR,c₁,hs',hz,hlabels,hseed,hlm,hrm,hmask,hdst,hK,
      hseed',hn,hn',Expr.eval_load_of_eq hhdr ht.depth,Expr.eval_load_of_eq hlr ht.rank,
      Expr.eval_load_of_eq hrr ht.rank',hl,hld,hlv,hright,hrd,hmask',hrv,hdst',hstart,hcount,
      htmp,ha,hcost,hc',hout]
    dsimp only [sampleArgs,PriceLink.sampleArgs,PriceLink.drawArgs,Ptr.args]
    rw [class_modulus]
    rfl
  · simp only [Arg.finish,evalArgs,hM,hC,ha,Expr.eval_reg_of_eq (w := W) hr.src,
      Expr.eval_reg_of_eq (w := W) hr.dst,hs',hz,hk,hout,hB,htmp]
    rfl

end GraphicMI.Ram.Raw
