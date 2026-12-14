module

public import GraphicMI.Ram.PackPublish

/-! The integer packing stage receives the two comparison score columns
as part of its immutable input. A fixed output buffer is placed directly
before the recursive trial's working storage. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup Fresh.Driver ColorPublisher PackCompare
open Expr (const load reg bin)

variable {m n k W N b A base ans dst f j R : ℕ} {G : LGraph (Fin n) (Fin m)}
    {a : Fin m → ℤ} {weight : Bool} {p : Program} {st : State}

def layout (m base : ℕ) : Addr := ⟨6,6+m,6+2*m,6+3*m,base+(m+1)⟩

def len := load (const 0)
def args := [len,load (const 4),reg 1]
def work := bin .add (reg 2) (bin .add (reg 0) (const 1))

def innerArgs :=
  [reg 0,const 6,bin .add (const 6) (reg 0),
    bin .add (const 6) (bin .mul (const 2) (reg 0)),
    bin .add (const 6) (bin .mul (const 3) (reg 0)),
    work,load (const 1),load (const 2),load (const 3),reg 1]

def guardArgs := [reg 1,bin .add work (const 1),reg 2,work]

def publishBody : Stmt :=
  .seq (.call 3 27 innerArgs) (.seq (.call 4 24 guardArgs) (.ret (.reg 3)))

def call := Stmt.call 3 23 args

def wrapper (code : List Stmt) := [copyWords,publishBody] ++ (guardCode 24 ++ code)

def program (R : ℕ) (code : List Stmt) :=
  Padded.program 21 (Repeat.entry R 22 call len :: wrapper code)

theorem links (R code) :
    let p := program R code
    p.HasAt 22 [copyWords] ∧ p.procs[23]? = some publishBody ∧
    p.HasAt 24 (guardCode 24) ∧ p.HasAt 27 code := by
  let p := program R code
  have h₁ : p.HasAt 22 (wrapper code) :=
    tail_at (l := [Repeat.entry R 22 call len])
    (Padded.placed 21 (Repeat.entry R 22 call len :: wrapper code))
  have h₂ : p.HasAt 23 ([publishBody] ++ (guardCode 24 ++ code)) := tail_at (l := [copyWords]) h₁
  have h₃ : p.HasAt 24 (guardCode 24 ++ code) := tail_at (l := [publishBody]) h₂
  exact ⟨head_at (l := [copyWords]) (m := [publishBody] ++ (guardCode 24 ++ code)) h₁,h₂.head,head_at h₃,tail_at h₃⟩

def header (m N b A k : ℕ) (weight : Bool) := Assn.list 0 [m,N,b,A,k,weight.toNat]

theorem input_layout (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (weight : Bool)
    (N b A k base : ℕ) :
    Assn.list 0 (integer G a weight N b A k) =
      header m N b A k weight * input G a (layout m base) := by
  simp only [integer,PackCompare.input,input,header,layout,Assn.list_append,List.length_append,
    src_length,dst_length,Perturb.signs_length,zero_add,
    show [m,N,b,A,k,weight.toNat].length = 6 by rfl,mul_assoc]
  rw [two_mul,show 3*m=m+m+m by omega]
  simp only [Nat.add_assoc]

theorem eval (hs : 6+4*m < 2^W) (hbase : base+(m+1) < 2^W)
    (hc : ListAt st.mem 0 (integer G a weight N b A k)) (hb : st.regs 1 = base) :
    evalArgs W st args = some [m,k,base] ∧
    evalArgs W (startState [m,k,base] st.mem st.pos) innerArgs =
      some ((layout m base).args m N b A k) := by
  have h0 : st.mem 0 = m := hc 0 (by simp)
  have h1 : st.mem 1 = N := hc 1 (by simp; omega)
  have h2 : st.mem 2 = b := hc 2 (by simp; omega)
  have h3 : st.mem 3 = A := hc 3 (by simp; omega)
  have h4 : st.mem 4 = k := hc 4 (by simp; omega)
  simp [args,innerArgs,layout,Addr.args,evalArgs,Expr.eval,startState,work,len,
    h0,h1,h2,h3,h4,hb,BinOp.eval,hbase,show 1 < 2^W by omega,show 2 < 2^W by omega,
    show 3 < 2^W by omega,show 4 < 2^W by omega,show 6 < 2^W by omega,show m+1 < 2^W by omega,
    show 6+m < 2^W by omega,show 6+2*m < 2^W by omega,show 6+3*m < 2^W by omega,
    show 2*m < 2^W by omega,show 3*m < 2^W by omega]

theorem eval_guard {v : State} {last : ℕ}
    (hr : v.regs = Function.update (startState [m,k,base] st.mem st.pos).regs 3 last)
    (hbase : base+(m+1)+1 < 2^W) :
    evalArgs W v guardArgs = some [k,(layout m base).base+1,base,(layout m base).base] := by
  simp [guardArgs,work,layout,evalArgs,Expr.eval,BinOp.eval,hr,startState,hbase,
    show 1 < 2^W by omega,show m+1 < 2^W by omega,show base+(m+1) < 2^W by omega]

theorem alloc (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (weight : Bool)
    (N b A k base : ℕ) (hbase : base+(m+1) < 2^W) :
    Assn.list 0 (integer G a weight N b A k) * tail W base =
      before G a (layout m base) W * (header m N b A k weight * Assn.free base (m+1)) := by
  rw [input_layout G a weight N b A k base,before]
  unfold tail
  rw [show 2^W-base = (m+1)+(2^W-(base+(m+1))) by omega,Assn.free_add']
  dsimp only [layout]
  ac_rfl

theorem slot_room (hs : st.regs 1 ≤ frontier N R j) (hj : j+2 ≤ (N+2)^1)
    (hd : 4 ≤ R) (hm : m ≤ N) (hk : k ≤ m)
    (hw : (1+R+1)*Ram.bits N ≤ W) :
    st.regs 1+(m+1) ≤ frontier N R (j+1) ∧
    st.regs 1+(m+1)+1+2*k < 2^W := by
  have hN := (Nat.le_self_pow (by omega : R ≠ 0) (N+2)).trans (below N R)
  have h2 := (Nat.pow_le_pow_right (show 0 < N+2 by omega) (by omega : 2 ≤ R)).trans (below N R)
  have h3 : st.regs 1+(m+1)+1+2*k < frontier N R (j+1) := by
    rw [frontier,Nat.succ_mul j]
    unfold frontier at hs
    nlinarith
  have h5 := room_encoded hw hj hs (Nat.le_refl _) (Nat.two_pow_pos _)
  refine ⟨by omega,?_⟩
  have h6 : m+1+1+2*k ≤ 2^(R*Ram.bits N) := by nlinarith
  rw [pow_succ] at h5
  omega

end GraphicMI.Ram.PackTrial
