module

public import GraphicMI.Ram.NodeCode

/-! Evaluation of the six prologue arguments and the fifty arguments
of the scaled solver. Arithmetic overflow is excluded at every step. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM WordRAM.Sep CentroidRoots TrialSetup

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

variable {z : Place} {k n m N w b A : ℕ} {st : State} {G : LGraph (Fin n) (Fin m)}

structure Common (z : Place) (k m N w : ℕ) (st : State) : Prop where
  mEval : Arg.m.eval w st = some m
  first : Arg.k.eval w st = some (k/2)
  second : Arg.l.eval w st = some (k-k/2)
  size : Arg.n.eval w st = some N
  slot : Arg.slot.eval w st = some z.slot
  hdr : Arg.hdr.eval w st = some (z.hdr m)

variable (hr : Regs z k n st) (L : Limits z k m N b A w)

include L

include hr
theorem common (hd : Data z m N b A st) : Common z k m N w st := by
  have h := L.small
  have h₁ := L.graph
  unfold Child.space at h₁
  have h₂ := L.finish
  unfold Place.finish Place.base Place.hdr at h₂
  have cn {i : ℕ} (hi : i ≤ 36) := Expr.eval_const (st := st) (hi.trans_lt h)
  have hu := Expr.eval_reg_of_eq (w := w) hr.budget
  have hs : Arg.slot.eval w st = some z.slot :=
    Expr.eval_add (Expr.eval_reg_of_eq hr.labels)
      (Expr.eval_mul (cn (by decide)) (Expr.eval_reg_of_eq hr.parent) (by omega)) (by omega)
  have hm : Arg.m.eval w st = some m := Expr.eval_load_of_eq hs hd.size
  have hk : Arg.k.eval w st = some (k/2) := Expr.eval_div hu (cn (by decide)) L.budget
  exact ⟨hm,hk,Expr.eval_sub hu hk L.budget,
    Expr.eval_load_of_eq (Expr.eval_reg_of_eq hr.env) (hd.env.row 0 (by simp)),
    hs,Expr.eval_add (Expr.eval_reg_of_eq hr.out)
      (Expr.eval_add (Expr.eval_mul (cn (by decide)) hm (by omega)) (cn (by decide)) (by omega))
      (by omega)⟩

theorem prepare_eval (hd : Data z m N b A st) :
    evalArgs w st Arg.prepare = some [N,b,A,k/2,k-k/2,z.hdr m] := by
  have c := common hr L hd
  have he := L.env
  have h₁ := Expr.eval_load_of_eq (Expr.eval_add (Expr.eval_reg_of_eq (w := w) hr.env)
    (Expr.eval_const (show 1 < 2^w by omega)) (by omega)) (hd.env.row 1 (by simp))
  have h₂ := Expr.eval_load_of_eq (Expr.eval_add (Expr.eval_reg_of_eq (w := w) hr.env)
    (Expr.eval_const (show 2 < 2^w by omega)) (by omega)) (hd.env.row 2 (by simp))
  simp only [Arg.prepare,evalArgs,c.size,h₁,h₂,c.first,c.second,c.hdr]
  rfl

theorem call_eval (flip : Bool)
    (hv : Raw.View (frame (G := G) (N := N) z b A k) st)
    (he : st.regs 6 = TrialDraw.modulus (scaledAlphabet (k/2) (k-k/2) N)) :
    evalArgs w st (Arg.call flip) =
      some (Split.arguments (G := G) (N := N) (z.trial m N b A) (z.scratch m N b A)
        flip b A (k/2) (k-k/2)) := by
  have hd := Data.after hv
  have c := common hr L hd
  have h := L.small
  have hm := L.edge
  have hx := L.graph
  unfold Child.space at hx
  have ha := L.env
  have hf := L.finish
  unfold Place.finish splitSpace at hf
  have hb : z.hdr m+11 = z.base m := rfl
  have hs : z.slot = z.x+3*z.mp := rfl
  have cn {i : ℕ} (hi : i ≤ 36) := Expr.eval_const (st := st) (hi.trans_lt h)
  have one := cn (by decide : 1 ≤ 36)
  have hcell (i : ℕ) (hi : i < 11) :
      (Arg.cell i).eval w st =
        some ((TrialParams.output N b A (k/2) (k-k/2))[i]'(by simpa [TrialParams.output] using hi)) :=
    Expr.eval_load_of_eq (Expr.eval_add c.hdr (cn (by omega)) (by omega)) (hv.parts.2.row i _)
  have hsg := Expr.eval_load_of_eq (Expr.eval_add (Expr.eval_reg_of_eq (w := w) hr.env)
    (cn (by decide : 3 ≤ 36)) (by omega)) (hd.env.row 3 (by simp))
  have hsz := Expr.eval_load_of_eq (Expr.eval_add (Expr.eval_reg_of_eq (w := w) hr.env)
    (cn (by decide : 4 ≤ 36)) (by omega)) (hd.env.row 4 (by simp))
  have hrank : Arg.rank.eval w st = some (z.slot+1) := Expr.eval_add c.slot one (by omega)
  have hinit : Arg.initial.eval w st = some (z.slot+1+1) := Expr.eval_add hrank one (by omega)
  have hroots : Arg.roots.eval w st = some (z.slot+1+1+m) :=
    Expr.eval_add hinit c.mEval (by omega)
  have ht : (Arg.cell 4).eval w st = some (scaledRounds N b A) := hcell 4 (by decide)
  have hcount : Arg.count.eval w st = some (scaledRounds N b A-1) := Expr.eval_sub ht one L.rounds
  have hdraws : Arg.draws.eval w st = some (Sampling.rounds N b A) :=
    Expr.eval_add hcount one (by unfold Sampling.rounds at hf; omega)
  have hseed : Arg.seed.eval w st = some (z.base m) := Expr.eval_add c.hdr (cn (by decide)) (by omega)
  have h2 : Arg.second.eval w st = some (z.base m+(m+m)) :=
    Expr.eval_add hseed (Expr.eval_add c.mEval c.mEval (by omega)) (by omega)
  have hmask : Arg.mask.eval w st = some (z.base m+(m+m)+Sampling.rounds N b A) :=
    Expr.eval_add h2 hdraws (by omega)
  have hmask' := Expr.eval_add hmask c.mEval (by omega)
  have hdst : Arg.dst.eval w st = some (z.base m+(m+m)+Sampling.rounds N b A+m+m) :=
    Expr.eval_add hmask' c.mEval (by omega)
  have hdst₁ := Expr.eval_add hdst c.mEval (by omega)
  have hdst₂ := Expr.eval_add hdst₁ c.mEval (by omega)
  have hdst₃ := Expr.eval_add hdst₂ c.mEval (by omega)
  have htmp : Arg.tmp.eval w st = some (z.finish m N b A) :=
    Expr.eval_add hseed (Expr.eval_add (Expr.eval_mul (cn (by decide)) c.mEval (by omega))
      hdraws (by omega)) ((Nat.lt_of_succ_lt L.finish))
  have hsrc : Arg.src.eval w st = some (z.x+m) :=
    Expr.eval_add (Expr.eval_reg_of_eq hr.labels) c.mEval (by omega)
  have hto := Expr.eval_add hsrc c.mEval (by omega)
  have hflip := cn (show flip.toNat ≤ 36 by cases flip <;> decide)
  have hzero := cn (by decide : 0 ≤ 36)
  have hdep := Expr.eval_load_of_eq c.hdr (hv.parts.2.row 0 (by simp [TrialParams.output]))
  have hprio := Expr.eval_load_of_eq hrank hv.parts.1.parts.2.get
  simp only [Arg.call,Arg.draw,Arg.solve,List.cons_append,List.nil_append,evalArgs,c.mEval,c.size,
    c.first,c.second,hcell 2 (by decide),hflip,hsg,hsz,Expr.eval_reg_of_eq (w := w) hr.labels,
    hseed,hinit,hzero,hmask,hdst,hcell 5 (by decide),Expr.eval_reg_of_eq (w := w) he,h2,
    Expr.eval_reg_of_eq (w := w) hr.vertices,hdep,hprio,hsrc,hto,hroots,hmask',
    hdst₁,hdst₂,hdst₃,Expr.eval_add htmp one L.finish,hcell 1 (by decide),
    hcell 6 (by decide),hcell 7 (by decide),hcell 8 (by decide),hcell 9 (by decide),
    hcount,hcell 10 (by decide),htmp,one,Expr.eval_reg_of_eq (w := w) hr.out]
  rfl

end GraphicMI.Ram.ScaledTrial.Node
