module

public import GraphicMI.Ram.ArborContract
public import GraphicMI.Ram.RawEntry

/-! Layout and program linkage for a complete arboricity trial. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM WordRAM.Sep
open Expr (reg const load bin)

variable {n m N b e W base f R : ℕ} {G : LGraph (Fin n) (Fin m)} {st : State}

def layout (m base : ℕ) : PackTrial.Addr := ⟨4,4+m,4+2*m,4+3*m,base⟩

def raw (G : LGraph (Fin n) (Fin m)) (N b : ℕ) :=
  [m,N,b,1] ++ (srcCells G ++ dstCells G)

def words (G : LGraph (Fin n) (Fin m)) (N b : ℕ) :=
  raw G N b ++ List.replicate (m+m) 1

@[simp] theorem raw_length : (raw G N b).length = 4+2*m := by simp [raw]; omega
@[simp] theorem words_length : (words G N b).length = 4+4*m := by simp [words]; omega

theorem size_mem : N ∈ raw G N b := by simp [raw]

theorem length_le (hm : m ≤ N) : (raw G N b).length ≤ 8*(N+2) := by
  rw [raw_length]; omega

theorem values_le (hG : Raw.Names G N e) (hm : m ≤ N) (hb : b ≤ N) :
    ∀ v ∈ raw G N b, v ≤ (N+2)^(e+1) := by
  have hN : N+2 ≤ (N+2)^(e+1) := Nat.le_self_pow (by omega) _
  intro v hv
  simp only [raw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    srcCells,dstCells,List.mem_ofFn] at hv
  rcases hv with (rfl | rfl | rfl | rfl) | (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · omega
  · omega
  · omega
  · omega
  · exact (hG i).1
  · exact (hG i).2

theorem layout_words (G : LGraph (Fin n) (Fin m)) (N b base : ℕ) :
    Assn.list 0 (words G N b) =
      Assn.list 0 [m,N,b,1] * PackTrial.input G (fun _ => 1) (layout m base) := by
  simp only [words,raw,PackTrial.input,layout,Perturb.signs,Perturb.mags,
    Pi.neg_apply,List.ofFn_const,List.replicate_add,List.append_assoc,Assn.list_append,
    List.length_replicate,src_length,dst_length,zero_add,mul_assoc,
    show [m,N,b,1].length = 4 by rfl]
  rw [two_mul,show 3*m=m+m+m by omega]
  simp [Perturb.sign,Nat.add_assoc]

def num := load (const 0)
def ptr (i : ℕ) := bin .add (const 4) (bin .mul (const i) num)

def args : List Expr :=
  [num,const 4,ptr 1,ptr 2,ptr 3,reg 1,load (const 1),load (const 2),const 1]

def len := bin .add (bin .mul (const 3) num) (const 1)

def first (R f : ℕ) := Repeat.entry R 1 (.call 3 f args) len

theorem eval (hs : 4+4*m < 2^W) (h : ListAt st.mem 0 (words G N b)) :
    evalArgs W st args = some (ArborTrial.args (layout m (st.regs 1)) m N b) ∧
      len.eval W st = some (m+m+m+1) := by
  have cn {k : ℕ} (hk : k ≤ 4) := Expr.eval_const (st := st) (hk.trans_lt (by omega : 4 < 2^W))
  have h0 : num.eval W st = some m :=
    Expr.eval_load_of_eq (cn (by decide : 0 ≤ 4)) (h 0 (by simp))
  have h1 : (load (const 1)).eval W st = some N :=
    Expr.eval_load_of_eq (cn (by decide)) (h 1 (by simp; omega))
  have h2 : (load (const 2)).eval W st = some b :=
    Expr.eval_load_of_eq (cn (by decide)) (h 2 (by simp; omega))
  have hptr (i : ℕ) (hi : i ≤ 3) : (ptr i).eval W st = some (4+i*m) := by
    have := Nat.mul_le_mul_right m hi
    exact Expr.eval_add (cn (by decide)) (Expr.eval_mul (cn (by omega)) h0 (by omega)) (by omega)
  constructor
  · simp [args,evalArgs,h0,h1,h2,hptr 1 (by decide),hptr 2 (by decide),hptr 3 (by decide),
      cn (by decide : 4 ≤ 4),cn (by decide : 1 ≤ 4),Expr.eval_reg,layout,ArborTrial.args]
  · rw [show m+m+m+1 = 3*m+1 by omega]
    exact Expr.eval_add (Expr.eval_mul (cn (by decide)) h0 (by omega)) (cn (by decide)) (by omega)

end GraphicMI.Ram.ArborEntry
