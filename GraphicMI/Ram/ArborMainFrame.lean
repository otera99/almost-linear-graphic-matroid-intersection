module

public import GraphicMI.Ram.ArborStage
public import GraphicMI.Ram.ArborBoot
import Mathlib.Tactic.Linarith

/-! Split the initial free suffix into the output, compaction area,
scratch space for the density witness and the remainder for searches. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep TrialSetup Fresh.Driver
open scoped ENNReal

set_option maxHeartbeats 1500000
variable {m n w N R j b T u v last : ℕ} {x : PackTrial.Addr}
    {st z : State} (G : LGraph (Fin n) (Fin m))

theorem main_room (hR : 8 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ w)
    (hm : 2*m ≤ N) (hN : 8 ≤ N)
    (hj : j+stride m ≤ (N+2)^1) (hx : x.base ≤ frontier N R j) :
    Bounds m n w (locate x.base m) ∧
    advance m x.base ≤ frontier N R (j+2) ∧
    (locate x.base m).x+(17*m+1) < 2^w ∧ 29 < 2^w := by
  have hsmall : 49*m+30+(2*m*m+2*m+1) ≤ 2^(R*Ram.bits N) := by
    refine le_trans ?_ (below N _)
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N+2)
      (by omega : 3 ≤ R))
    nlinarith [Nat.mul_le_mul hm hm,Nat.mul_le_mul_left N hN,Nat.zero_le (N^3)]
  have hj' : j+2 ≤ (N+2)^1 := by unfold stride at hj; omega
  have he := room_encoded hw hj' hx (Nat.le_refl _) (Nat.two_pow_pos _)
  rw [pow_succ] at he
  have ha : advance m x.base ≤ frontier N R (j+2) := by
    rw [frontier,Nat.add_mul j 2]
    unfold frontier at hx
    dsimp only [advance,locate]
    omega
  refine ⟨?_,ha,?_,by omega⟩
  · constructor <;> (try dsimp only [locate,Slots.u]) <;> omega
  · dsimp only [locate]; omega

theorem main_eval (hb : Bounds m n w (locate x.base m)) (hc : 29 < 2^w)
    (hr : st.regs = argRegs (args x m N b))
    (hz : z.regs = Function.update st.regs 9 (vertices G)) :
    evalArgs w st Arg.start = some [m,x.s,x.t,(locate x.base m).x] ∧
    evalArgs w z Arg.loop =
      some (vs (restart x (advance m x.base)) (locate x.base m) m N b (vertices G) 0 m) := by
  have hf := hb.h
  dsimp only [locate] at hf
  simp [Arg.start,Arg.loop,Arg.first,Arg.point,vs,restart,advance,locate,Slots.u,args,
    evalArgs,Expr.eval,BinOp.eval,hz,hr,argRegs,
    show 1 < 2^w by omega,show 2 < 2^w by omega,show 17 < 2^w by omega,hc,
    show m+m < 2^w by omega,show m+m+m < 2^w by omega,show m+m+m+2 < 2^w by omega,
    show x.base+(m+m+m+2) < 2^w by omega,show 17*m < 2^w by omega,
    show 17*m+1 < 2^w by omega,show x.base+(m+m+m+2)+(17*m+1) < 2^w by omega,
    show 29*m < 2^w by omega,hf,show x.base+(m+m+m+2)+m < 2^w by omega,
    show x.base+(m+m+m+2)+m+m < 2^w by omega,show x.base+(m+m+m+2)+m+m+1 < 2^w by omega]

def savedInput (x : PackTrial.Addr) (m w : ℕ) :=
  let a := locate x.base m
  Assn.list x.sg (Perturb.signs (-(fun _ : Fin m => (1:ℤ)))) *
    Assn.list x.sz (Perturb.mags (-(fun _ : Fin m => (1:ℤ)))) *
    reserved x.base m * Assn.free a.h (29*m) * tail w (advance m x.base)

theorem main_alloc (hb : Bounds m n w (locate x.base m)) :
    PackTrial.before G (fun _ => 1) x w =
      initPre G x.s x.t (locate x.base m).x * savedInput x m w := by
  have hf := hb.h
  dsimp only [locate] at hf
  dsimp only [PackTrial.before,PackTrial.input,initPre,savedInput,reserved,tail,advance,locate]
  rw [show 2^w-x.base = (m+m+m+2)+((17*m+1)+(29*m+
        (2^w-(x.base+(m+m+m+2)+(17*m+1)+29*m)))) by omega,
      Assn.free_add' x.base (m+m+m+2),Assn.free_add' (x.base+(m+m+m+2)) (17*m+1),
      Assn.free_add' (x.base+(m+m+m+2)+(17*m+1)) (29*m)]
  ac_rfl

theorem main_ready :
    initPost G x.s x.t (locate x.base m).x * savedInput x m w =
    startAt G (restart x (advance m x.base)) (locate x.base m) w := by
  dsimp only [initPost,savedInput,startAt,beforeQuery,extra,restart,PackTrial.before,PackTrial.input,
    locate,Slots.u]
  ac_rfl

theorem main_after (Z : Option (Fresh.Arbor.Boundary G)) :
    endAt G (restart x (advance m x.base)) (locate x.base m) w Z last = after G x w Z last := by
  dsimp only [endAt,after,answer,locate,restart,PackTrial.input]
  ac_rfl

theorem main_time {B : ℝ≥0∞}
    (hu : (u:ℝ≥0∞) ≤ (initTime m:ℝ≥0∞)+1+argsSize Arg.start)
    (hv : (v:ℝ≥0∞) ≤ B + (duration m T (Nat.clog 2 m):ℝ≥0∞) + argsSize Arg.loop) :
    ((u+(v+2+1)+1:ℕ):ℝ≥0∞)+1 ≤
      B + ((initTime m + duration m T (Nat.clog 2 m) + 1000:ℕ):ℝ≥0∞) := by
  have hi : u ≤ initTime m+1+argsSize Arg.start := by exact_mod_cast hu
  have hn : argsSize Arg.start + argsSize Arg.loop ≤ 300 := by decide
  rw [← Nat.cast_succ,show (u+(v+2+1)+1).succ = v+(u+5) by omega,Nat.cast_add]
  refine (add_le_add_left hv _).trans ?_
  rw [add_assoc,add_assoc,← Nat.cast_add,← Nat.cast_add]
  exact add_le_add_right (Nat.cast_le.mpr (by omega)) _

end GraphicMI.Ram.ArborTrial
