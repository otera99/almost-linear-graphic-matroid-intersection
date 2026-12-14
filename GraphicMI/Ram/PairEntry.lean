module

public import GraphicMI.Ram.PackingRootRun
public import GraphicMI.Ram.PackingBudget
public import GraphicMI.Ram.ColorPair
public import GraphicMI.Ram.PackContract
public import GraphicMI.Ram.UnitEnv
public import GraphicMI.Ram.RawAlgorithm

/-! Input encoding and linkage for the common packing solver. The
header records the true edge count, the padded size, the confidence
parameter, a profit bound, and the two numbers of forests. -/

@[expose] public section
namespace GraphicMI.Ram.PairEntry
open WordRAM WordRAM.Sep Fresh.Driver ScaledTrial
open Expr (reg const load bin)

variable {m n r N b d A W k l base : ℕ} {G : LGraph (Fin n) (Fin m)}
    {H : LGraph (Fin r) (Fin m)} {a : Fin m → ℤ} {st : State}

def inputWords (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A k l : ℕ) := [m,N,b,A,k,l] ++ Raw.cells G H a

@[simp] theorem input_length : (inputWords G H a N b A k l).length = 6+6*m := by
  rw [inputWords,List.length_append,Raw.cells_length]
  rfl

theorem size_mem : N ∈ inputWords G H a N b A k l := by simp [inputWords]

theorem length_le (hm : m ≤ N) : (inputWords G H a N b A k l).length ≤ 8*(N+2) := by
  rw [input_length]; omega

theorem values_le (hG : Raw.Names G N d) (hH : Raw.Names H N d)
    (hm : m ≤ N) (hk : k+l ≤ N) (hb : b ≤ N) (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A) :
    ∀ v ∈ inputWords G H a N b A k l, v ≤ (N+2)^(d+1) := by
  have hN : N+2 ≤ (N+2)^(d+1) := Nat.le_self_pow (by omega) _
  intro v hv
  by_cases h : v = k ∨ v = l
  · omega
  apply Raw.values_le hG hH hm hb hA ha v
  simp only [inputWords,Raw.inputWords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
  tauto

def ans (m base : ℕ) := base+(m+m+1)
def dst (m base : ℕ) := ans m base + 1
def env (m k l base : ℕ) := dst m base + 2*(k+l)
def start (m k l base : ℕ) := env m k l base + 5 + m + m
def layout (m k l base : ℕ) : Raw.Addr := ⟨6,6+m,6+2*m,6+3*m,6+4*m,6+5*m,start m k l base⟩
def header (m N b A k l : ℕ) := Assn.list 0 [m,N,b,A,k,l]

def num := load (const 0)
def len := bin .mul (const 2) num
def args := [num,load (const 1),load (const 2),load (const 3),load (const 4),load (const 5),reg 1]
def statusPtr := bin .add (reg 6) (bin .add (bin .add (reg 0) (reg 0)) (const 1))
def listsPtr := bin .add statusPtr (const 1)
def envPtr := bin .add listsPtr (bin .mul (const 2) (bin .add (reg 4) (reg 5)))
def ptr (i : ℕ) := bin .add (const 6) (bin .mul (const i) (reg 0))
def initArgs := [reg 0,reg 1,reg 2,reg 3,envPtr]
def rootArgs := [reg 0,const 6,ptr 1,ptr 2,ptr 3,ptr 4,ptr 5,reg 7,reg 1,reg 2,reg 3,
  reg 4,reg 5,envPtr,statusPtr,listsPtr]
def guardArgs := [reg 0,reg 4,reg 5,listsPtr,reg 6,statusPtr]

def body : Stmt := .seq (.call 7 3 initArgs) (.seq (.call 8 8 rootArgs)
  (.seq (.call 9 5 guardArgs) (.ret (.reg 8))))
def call := Stmt.call 3 2 args
def program (Q : Program) (c D : ℕ) : Program :=
  ⟨[Repeat.entry D 1 call len,copyWords,body] ++ (UnitEnv.code 3 ++
    (ColorPublisher.pairCode 5 ++ (PackingRoot.code 34 47 8 ++ Node.driver Q c 33)))⟩

theorem links (Q : Program) (c D : ℕ) :
    let p := program Q c D
    p.HasAt 1 [copyWords] ∧ p.procs[2]? = some body ∧ p.HasAt 3 (UnitEnv.code 3) ∧
    p.HasAt 5 (ColorPublisher.pairCode 5) ∧ p.HasAt 8 (PackingRoot.code 34 47 8) ∧
    p.HasAt 33 (Node.driver Q c 33) := by
  let p := program Q c D
  have h₁ : p.HasAt 3 (UnitEnv.code 3 ++ (ColorPublisher.pairCode 5 ++
      (PackingRoot.code 34 47 8 ++ Node.driver Q c 33))) :=
    Program.hasAt_append_right (l₁ := [Repeat.entry D 1 call len,copyWords,body]) (Program.hasAt_self _)
  have h₂ : p.HasAt 5 (ColorPublisher.pairCode 5 ++
      (PackingRoot.code 34 47 8 ++ Node.driver Q c 33)) := tail_at h₁
  have h₃ : p.HasAt 8 (PackingRoot.code 34 47 8 ++ Node.driver Q c 33) := tail_at h₂
  refine ⟨?_,rfl,head_at h₁,head_at h₂,head_at h₃,tail_at h₃⟩
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst i
  rfl

theorem eval (hs : 6+6*m < 2^W) (hc : ListAt st.mem 0 (inputWords G H a N b A k l)) :
    evalArgs W st args = some [m,N,b,A,k,l,st.regs 1] ∧ len.eval W st = some (m+m) := by
  have h0 : st.mem 0 = m := hc 0 (by simp)
  have h1 : st.mem 1 = N := hc 1 (by simp; omega)
  have h2 : st.mem 2 = b := hc 2 (by simp; omega)
  have h3 : st.mem 3 = A := hc 3 (by simp; omega)
  have h4 : st.mem 4 = k := hc 4 (by simp; omega)
  have h5 : st.mem 5 = l := hc 5 (by simp; omega)
  simp [args,num,len,evalArgs,Expr.eval,BinOp.eval,h0,h1,h2,h3,h4,h5,show 1 < 2^W by omega,
    show 2 < 2^W by omega,show 3 < 2^W by omega,show 4 < 2^W by omega,show 5 < 2^W by omega,
    two_mul,show m+m < 2^W by omega]

set_option maxHeartbeats 1400000 in
theorem eval_inner {u v : State} {last : ℕ} (hs : 6+6*m < 2^W)
    (ht : start m k l base < 2^W)
    (hr : st.regs = argRegs [m,N,b,A,k,l,base])
    (hu : u.regs = Function.update st.regs 7 (start m k l base))
    (hv : v.regs = Function.update u.regs 8 last) :
    evalArgs W st initArgs = some [m,N,b,A,env m k l base] ∧
    evalArgs W u rootArgs = some (PackingRoot.args (layout m k l base) m N b A k l
      (env m k l base) (ans m base) (dst m base)) ∧
    evalArgs W v guardArgs = some [m,k,l,dst m base,base,ans m base] := by
  unfold start env dst ans at ht
  simp [evalArgs,Expr.eval,BinOp.eval,initArgs,rootArgs,guardArgs,envPtr,listsPtr,statusPtr,ptr,
    hv,hu,hr,argRegs,PackingRoot.args,Raw.Addr.args,layout,start,env,dst,ans,
    show 1 < 2^W by omega,show 2 < 2^W by omega,show 3 < 2^W by omega,
    show 4 < 2^W by omega,show 5 < 2^W by omega,show 6 < 2^W by omega,
    show m < 2^W by omega,show 6+m < 2^W by omega,show 6+2*m < 2^W by omega,show 6+3*m < 2^W by omega,
    show 6+4*m < 2^W by omega,show 6+5*m < 2^W by omega,show 2*m < 2^W by omega,
    show 3*m < 2^W by omega,show 4*m < 2^W by omega,show 5*m < 2^W by omega,
    show m+m < 2^W by omega,show m+m+1 < 2^W by omega,show base+(m+m+1) < 2^W by omega,
    show base+(m+m+1)+1 < 2^W by omega,show k+l < 2^W by omega,show 2*(k+l) < 2^W by omega,
    show base+(m+m+1)+1+2*(k+l) < 2^W by omega]

end GraphicMI.Ram.PairEntry
