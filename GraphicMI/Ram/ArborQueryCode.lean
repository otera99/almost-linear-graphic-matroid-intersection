module

public import GraphicMI.Ram.ArborQuery

/-! A uniform packing-query procedure. The zero and one cases need
only fill the status cell and optionally copy a spanning forest. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM WordRAM.Sep WordRAM.Std TrialSetup
open ColorPublisher (guardCode)
open Expr (reg bin const)

wram_def quick (copyP : ℕ) (m,k,u,base) {
  mem[base] := 1
  if k { t := copyP(u,base+1,m) }
  return base+(m+1)
}

def quickCode (f : ℕ) := [quick (f+1),WordRAM.Std.copy]
def quickArgs := [reg 0,reg 9,reg 10,reg 5]
def quickBody (f : ℕ) := Stmt.seq (.call 11 f quickArgs) (.ret (.reg 11))

def packPtr := bin .add (reg 5) (bin .add (reg 0) (const 1))
def packArgs :=
  [reg 0,reg 1,reg 2,reg 3,reg 4,packPtr,reg 6,reg 7,reg 8,reg 9]
def publishArgs := [reg 9,bin .add packPtr (const 1),reg 5,packPtr]
def deepBody (guardP pack : ℕ) : Stmt :=
  .seq (.call 11 pack packArgs) (.seq (.call 12 guardP publishArgs) (.ret (.reg 11)))
def check := bin .lt (reg 9) (const 2)
def dispatch (f pack : ℕ) := Stmt.cond check (quickBody (f+1)) (deepBody (f+3) pack)
def queryCode (f pack : ℕ) :=
  [dispatch f pack] ++ (quickCode (f+1) ++ guardCode (f+3))

@[simp] theorem queryCode_length (f pack : ℕ) : (queryCode f pack).length = 6 := rfl

variable {k m N b w u f pack j R : ℕ} {x : PackTrial.Addr} {p : Program} {st : State}

theorem query_parts (hp : p.HasAt f (queryCode f pack)) :
    p.procs[f]? = some (dispatch f pack) ∧ p.HasAt (f+1) (quickCode (f+1)) ∧
    p.HasAt (f+3) (guardCode (f+3)) := by
  have hh : p.HasAt (f+1) (quickCode (f+1) ++ guardCode (f+3)) := tail_at hp
  exact ⟨hp.head,head_at hh,tail_at hh⟩

def inside (x : PackTrial.Addr) (m : ℕ) : PackTrial.Addr :=
  {x with base := x.base+(m+1)}

theorem query_room (hR : 8 ≤ R) (hw : (1+R+1)*Ram.bits N ≤ w)
    (hm : 2*m ≤ N) (hN : 8 ≤ N) (hk : k ≤ m)
    (hj : j+2 ≤ (N+2)^1) (hx : x.base ≤ frontier N R j) :
    (inside x m).base ≤ frontier N R (j+1) ∧ (inside x m).base+1+2*k < 2^w ∧
    (inside x m).base ≤ frontier N R (j+2) ∧ 2 < 2^w := by
  have hsmall : 3*m+8 ≤ 2^(R*Ram.bits N) := by
    refine le_trans ?_ (below N _)
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N+2) (by omega : 2 ≤ R))
    nlinarith
  have hs : x.base+(m+1) ≤ frontier N R (j+1) := by
    rw [frontier,Nat.succ_mul j]
    unfold frontier at hx
    omega
  have he := room_encoded hw hj hx (Nat.le_refl _) (Nat.two_pow_pos _)
  rw [pow_succ] at he
  exact ⟨hs,by change x.base+(m+1)+1+2*k < 2^w; omega,hs.trans (Nat.mul_le_mul_right _ (by omega)),by omega⟩

theorem query_eval (hr : st.regs = argRegs (x.args m N b 1 k ++ [u]))
    (hx : (inside x m).base+1+2*k < 2^w) (hw : 2 < 2^w) :
    check.eval w st = some (if k < 2 then 1 else 0) ∧
    evalArgs w st quickArgs = some [m,k,u,x.base] ∧
    evalArgs w st packArgs = some ((inside x m).args m N b 1 k) := by
  change x.base+(m+1)+1+2*k < 2^w at hx
  have he : (if k ≤ 1 then 1 else 0) < 2^w := by split <;> omega
  simp [check,quickArgs,packArgs,packPtr,inside,evalArgs,Expr.eval,BinOp.eval,hr,PackTrial.Addr.args,
    argRegs,he,hw,show 1 < 2^w by omega,show m+1 < 2^w by omega,show x.base+(m+1) < 2^w by omega]

theorem publish_eval {v : State} {last : ℕ}
    (hr : st.regs = argRegs (x.args m N b 1 k ++ [u]))
    (hv : v.regs = Function.update st.regs 11 last)
    (hx : (inside x m).base+1+2*k < 2^w) :
    evalArgs w v publishArgs = some [k,(inside x m).base+1,x.base,(inside x m).base] := by
  change x.base+(m+1)+1+2*k < 2^w at hx
  simp [publishArgs,packPtr,inside,evalArgs,Expr.eval,BinOp.eval,hv,hr,PackTrial.Addr.args,argRegs,
    show 1 < 2^w by omega,show m+1 < 2^w by omega,show x.base+(m+1) < 2^w by omega,
    show x.base+(m+1)+1 < 2^w by omega]

end GraphicMI.Ram.ArborTrial
