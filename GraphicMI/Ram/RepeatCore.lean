module

public import GraphicMI.Ram.Block
public import GraphicMI.SamplingClear
public import WordRAM.CopyWords
public import WordRAM.Sep.HighMem
public import WordRAM.Entry
import WordRAM.Sep.Spec

/-!
# Restarting a randomized procedure on a single Word RAM

Register 0 is the immutable input length. Register 1 points to the first
unused word, 2 counts down a block of trials, and 3 receives the new
frontier. Attempts use fresh space within each block. Only the last
rejection in a block pays to zero the whole allocated arena. The success
branch copies its payload back to address zero.
-/

@[expose] public section
namespace GraphicMI.Ram.Repeat

open WordRAM WordRAM.Sep Sampling
open scoped ENNReal

def init (D : ℕ) : Stmt :=
  .seq (.assign 1 (.reg 0)) (.assign 2 (.const (block D)))

def source : Expr := .bin .add (.reg 1) (.const 1)

def finish (f : ℕ) (len : Expr) : Stmt :=
  .seq (.assign 4 len) (.seq (.call 3 f [source,.const 0,.reg 4]) (.ret (.reg 4)))

def dec : Expr := .bin .sub (.reg 2) (.const 1)

def advance (D : ℕ) : Stmt :=
  .seq (.assign 1 (.reg 3)) (.cond dec (.assign 2 dec)
    (.seq (clearHeap 0 1) (.assign 2 (.const (block D)))))

def body (D f : ℕ) (trial : Stmt) (len : Expr) : Stmt :=
  .seq trial (.cond (.load (.reg 1)) (finish f len) (advance D))

def loop (D f : ℕ) (trial : Stmt) (len : Expr) : Stmt :=
  .loop (.const 1) (body D f trial len)

def entry (D f : ℕ) (trial : Stmt) (len : Expr) : Stmt :=
  .seq (init D) (loop D f trial len)

def overhead (xs : List ℕ) (len : Expr) := len.size + 17*xs.length + 100

structure Input (xs : List ℕ) (W N D j : ℕ) (st : State) : Prop where
  words : WordsOk W st
  length : st.regs 0 = xs.length
  base : xs.length ≤ st.regs 1
  space : st.regs 1 ≤ frontier N D j
  cells : ListAt st.mem 0 xs
  fresh : ZeroFrom st.mem (st.regs 1)

structure Finish (xs out : List ℕ) (len : Expr) (W : ℕ) (z : State) : Prop where
  flag : z.mem (z.regs 1) ≠ 0
  cells : ListAt z.mem (z.regs 1+1) out
  length : len.eval W z = some out.length
  small : out.length ≤ xs.length
  room : z.regs 1+1+out.length ≤ 2^W
  ptr : z.regs 1+1 < 2^W

def Post {β : Type*} (xs : List ℕ) (encode : β → List ℕ) (len : Expr)
    (W : ℕ) (z : State) : Option β → Prop
  | none => z.mem (z.regs 1) = 0
  | some x => Finish xs (encode x) len W z

/-- The trial may depend on the random tape through precisely the
indicated suffix. Neither its outcome nor its statistical bounds change
with the chosen arena or the number of rejections so far. -/
def Step {β : Type*} (xs : List ℕ) (encode : β → List ℕ) (len : Expr)
    (W N D stride T : ℕ) (p : Program) (trial : Stmt) (A : Attempt β) (c : Cost) :=
  ∀ {j : ℕ} {st : State}, j+stride ≤ (N+2)^1 → Input xs W N D j st →
    ∀ {q : ℕ} {ω : Bits} {result}, A.read (skipBits st.pos ω) = some (q,result) →
    ∃ z t last, Runs W p ω trial st .normal z t ∧
      (t : ℝ≥0∞) ≤ T + c (skipBits st.pos ω) ∧ z.pos = st.pos+q ∧
      z.regs = Function.update st.regs 3 last ∧ st.regs 1 ≤ last ∧ last < 2^W ∧
      last ≤ frontier N D (j+stride) ∧ ListAt z.mem 0 xs ∧ ZeroFrom z.mem last ∧
      Post xs encode len W z result

variable {xs ys : List ℕ} {W N D j f : ℕ} {p : Program} {ω : Bits}
  {st : State} {len : Expr}

theorem init_runs (hx : xs.length < 2^W) (hfit : xs.length ≤ frontier N D 1)
    (hw : ∀ x ∈ xs, x < 2^W) (hk : block D < 2^W) :
    ∃ st, Runs W p ω (init D) (startState [xs.length] (initMem xs) 0) .normal st 5 ∧
      Input xs W N D 1 st ∧ st.regs 2 = block D ∧ st.pos = 0 := by
  let u := startState [xs.length] (initMem xs) 0
  let v := {u with regs := Function.update u.regs 1 xs.length}
  let z := {v with regs := Function.update v.regs 2 (block D)}
  have h : Runs W p ω (init D) u .normal z 5 := by
    refine runs_seq_iff.mpr (.inr ⟨v,2,2,?_,?_,rfl⟩)
    · exact runs_assign_iff.mpr ⟨xs.length,by simp [u,startState,Expr.eval],rfl,rfl,rfl⟩
    · exact runs_assign_iff.mpr ⟨block D,by simp [Expr.eval,hk],rfl,rfl,rfl⟩
  have hu : WordsOk W u := by
    apply wordsOk_startState (by simpa using hx)
    intro a
    by_cases ha : a < xs.length
    · simpa [initMem,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
    · rw [zeroFrom_initMem xs a (by omega)]
      exact Nat.two_pow_pos _
  have hz : z.regs 1 = xs.length := by simp [z,v]
  exact ⟨z,h,⟨(h.wordsOk hu).1,by simp [z,v,u,startState],hz.ge,by rwa [hz],
    listAt_initMem xs,by rw [hz]; exact zeroFrom_initMem xs⟩,by simp [z],rfl⟩

theorem finish_runs (hp : p.HasAt f [copyWords]) (hw : 1 < 2^W)
    (hx : xs.length ≤ st.regs 1) (he : Finish xs ys len W st) :
    ∃ z t, Runs W p ω (finish f len) st (.returned ys.length) z t ∧
      t ≤ len.size + 17*xs.length + 30 ∧ ListAt z.mem 0 ys := by
  let u := {st with regs := Function.update st.regs 4 ys.length}
  have hu : Runs W p ω (.assign 4 len) st .normal u (len.size+1) :=
    runs_assign_iff.mpr ⟨ys.length,he.length,rfl,rfl,rfl⟩
  have hs := he.ptr
  have hl := he.small
  have ha : evalArgs W u [source,.const 0,.reg 4] = some [st.regs 1+1,0,ys.length] := by
    simp [u,evalArgs,source,Expr.eval,BinOp.eval,hw,hs]
  obtain ⟨v,k,_,hr,⟨a,b,n,heq,_,hcopy,_⟩,_,hreg,ht⟩ :=
    runs_call_of_meetsContract (r := 3) (copyWords_meetsContract hp) ha
      (by simp; omega) ⟨_,_,_,rfl,hw,he.room,by omega,.inl (by omega)⟩ ω
  cases heq
  have hv : v.regs 4 = ys.length := by rw [hreg 4 (by decide)]; simp [u]
  have hh : Runs W p ω (.ret (.reg 4)) v (.returned ys.length) v 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hv],rfl,rfl,rfl⟩
  refine ⟨v,_,runs_seq_iff.mpr (.inr ⟨_,_,_,hu,
    runs_seq_iff.mpr (.inr ⟨_,_,_,hr,hh,rfl⟩),rfl⟩),?_,copyWords_listAt he.cells rfl hcopy⟩
  change k ≤ 5 + (17*ys.length+10) + 1 at ht
  omega


def slot (D stride i : ℕ) := 1 + (i % block D)*stride

def clears (D i : ℕ) := (i+1)/block D - i/block D

theorem block_gt (D : ℕ) : 1 < block D := by unfold block degree; omega

theorem slot_le {i stride : ℕ} (h : 1 + block D * stride ≤ (N+2)^1) :
    slot D stride i + stride ≤ (N+2)^1 := by
  have he := Nat.mul_le_mul_right stride (Nat.mod_lt i (show 0 < block D from Nat.succ_pos _))
  unfold slot
  rw [Nat.succ_mul] at he
  omega

theorem advance_runs {stride i : ℕ} (hk : block D < 2^W) (hx : xs.length ≤ frontier N D 1)
    (hs : 1 + block D * stride ≤ (N+2)^1)
    (hw : WordsOk W st) (h0 : st.regs 0 = xs.length) (h2 : st.regs 2 = block D - i%block D)
    (h3 : xs.length ≤ st.regs 3) (hfit : st.regs 3 ≤ frontier N D (slot D stride i + stride))
    (hc : ListAt st.mem 0 xs) (hz : ZeroFrom st.mem (st.regs 3)) :
    ∃ z t, Runs W p ω (advance D) st .normal z t ∧
      t ≤ 20 + clears D i * (N+2)^degree D ∧ z.pos = st.pos ∧
      Input xs W N D (slot D stride (i+1)) z ∧ z.regs 2 = block D - (i+1)%block D := by
  let u := {st with regs := Function.update st.regs 1 (st.regs 3)}
  let r := block D - i%block D - 1
  have hgt := block_gt D
  have hlt := Nat.mod_lt i (show 0 < block D by omega)
  have hl : 1 < 2^W := by omega
  have hu : Runs W p ω (.assign 1 (.reg 3)) st .normal u 2 :=
    runs_assign_iff.mpr ⟨_,by simp [Expr.eval],rfl,rfl,rfl⟩
  have hd : dec.eval W u = some r := by
    simp [dec,Expr.eval,u,BinOp.eval,h2,hl,show r < 2^W by omega,r]
  have hmod := Nat.mod_add_mod_eq (a := i) (b := 1) (c := block D)
  rw [Nat.mod_eq_of_lt hgt] at hmod
  by_cases he : r = 0
  · have hem : (i+1)%block D = 0 := by unfold r at he; split at hmod <;> omega
    obtain ⟨v,k,hr,ht,hv,hp,hpre,hfresh⟩ := clear_block (p := p) (ω := ω)
      (st := u) (base := 0) (top := 1) (by decide) hl (by simp [u,h0])
      (by simp [u] : u.regs 1 = st.regs 3) h3 (hw.1 3) hz (slot_le hs) hfit
    let z := {v with regs := Function.update v.regs 2 (block D)}
    have run : Runs W p ω (advance D) st .normal z (2+(3+(k+2+1)+1)+1) := by
      refine runs_seq_iff.mpr (.inr ⟨_,_,_,hu,runs_cond_iff.mpr ⟨r,k+2+1,hd,?_,rfl⟩,rfl⟩)
      rw [ite_eq_left he]
      exact runs_seq_iff.mpr (.inr ⟨_,_,2,hr,runs_assign_iff.mpr
        ⟨block D,by simp [Expr.eval,hk],rfl,rfl,rfl⟩,rfl⟩)
    have h1 : z.regs 1 = xs.length := by simp [z,hv]
    refine ⟨_,_,run,?_,hp,⟨(run.wordsOk hw).1,by simp [z,hv,u,h0],
      h1.ge,by simpa [slot,hem,h1],?_,by rw [h1]; exact hfresh⟩,by simp [z,hem]⟩
    · simp only [clears,Nat.succ_div_of_mod_eq_zero hem,Nat.add_sub_cancel_left,one_mul]
      omega
    · intro a ha
      exact (hpre (0+a) (by omega)).trans (hc a ha)
  · have hem : (i+1)%block D = i%block D+1 := by unfold r at he; split at hmod <;> omega
    let z := {u with regs := Function.update u.regs 2 r}
    have run : Runs W p ω (advance D) st .normal z 11 := by
      refine runs_seq_iff.mpr (.inr ⟨u,2,8,hu,runs_cond_iff.mpr ⟨r,4,hd,?_,rfl⟩,rfl⟩)
      rw [ite_eq_right he]
      exact runs_assign_iff.mpr ⟨r,hd,rfl,rfl,rfl⟩
    have h1 : z.regs 1 = st.regs 3 := by simp [z,u]
    exact ⟨_,_,run,by omega,rfl,⟨(run.wordsOk hw).1,by simp [z,u,h0],
      by rwa [h1],by simpa [h1,slot,hem,Nat.succ_mul,Nat.add_assoc] using hfit,
      hc,by rw [h1]; exact hz⟩,by simp [z,r,hem,Nat.sub_sub]⟩

end GraphicMI.Ram.Repeat
