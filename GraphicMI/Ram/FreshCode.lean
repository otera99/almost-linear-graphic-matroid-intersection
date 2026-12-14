module

public import GraphicMI.Ram.FreshCall

/-!
# Recursive word-RAM procedure and its two-child verifier

The answer of a recursive call is written at its initial frontier. The
return register holds the next free word. The verifier saves counts
before either recursion, so neither child has to retain any scratch data.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM

def leafArgs : List Expr :=
  [.reg 3,.bin .add (.reg 3) (.bin .mul (.const 3) (.reg 2)),.reg 5,.reg 6]

def nodeArgs : List Expr :=
  [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4,.bin .add (.reg 5) (.const 1)]

def innerArgs : List Expr :=
  let k := Expr.bin .div (.reg 1) (.const 2)
  [.reg 0,.const 1,.reg 7,
   k,.bin .sub (.reg 1) k,.bin .add (.reg 5) (.const 1),.reg 8,.reg 5,.reg 6]

def returning (r f : ℕ) (args : List Expr) :=
  Stmt.seq (.call r f args) (.ret (.reg r))

/-- Arguments: environment, budget, parent size, local buffer,
vertex count, free frontier, descriptor array, local edge count. -/
def run (sample verify leaf : ℕ) :=
  Stmt.cond (.bin .eq (.reg 1) (.const 1))
    (returning 8 leaf leafArgs)
    (.seq (.call 8 sample nodeArgs) (returning 9 verify innerArgs))

def workerArgs : List Expr :=
  let u := Expr.bin .add (.reg 5) (.const 2)
  let v := Expr.bin .add u (.bin .add (.bin .mul (.const 18) (.reg 2)) (.const 2))
  let w := Expr.bin .mul (.const 3) (.reg 2)
  [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4,u,v,.load (.reg 5),
   .load (.bin .add (.reg 5) (.const 1)),.load (.bin .add u w),.load (.bin .add v w),
   .reg 6,.reg 7,.reg 8,.bin .add (.reg 8) (.bin .mul (.const 2) (.reg 3))]

/-- Arguments: environment, mode, parent size, left/right budgets,
children base, free frontier, result cell, descriptor array. -/
def verify (worker : ℕ) := returning 9 worker workerArgs

def leftArgs : List Expr := [.reg 0,.reg 3,.reg 2,.reg 5,.reg 7,.reg 11,.reg 13,.reg 9]
def rightArgs : List Expr := [.reg 0,.reg 4,.reg 2,.reg 6,.reg 8,.reg 15,.reg 14,.reg 10]
def endArgs : List Expr := [.reg 1,.reg 2,.reg 9,.reg 10,.reg 12,.reg 11,.reg 15,.reg 16]

def worker (recur merge : ℕ) :=
  Stmt.seq (.call 15 recur leftArgs)
    (.seq (.call 16 recur rightArgs) (returning 17 merge endArgs))

def code (f sample : ℕ) : List Stmt :=
  [run sample (f+1) (f+3), verify (f+2), worker f (f+4), putLeaf, putNode]

open TrialSetup WordRAM.Sep
open scoped ENNReal

variable {w f q : ℕ} {p : Program} {st : State} {args : List Expr} {hf : Heap}
    {σ ω : Bits} {T : ℝ≥0∞} {P : Assn} {ret : ℕ → Prop} {post : ℕ → Assn}
    {vs : List ℕ}

theorem return_call (h : Call w p f vs σ q T P ret post) (r : ℕ)
    (hw : WordsOk w st) (hv : evalArgs w st args = some vs) (ho : Owned w hf P st)
    (he : skipBits st.pos ω = σ) :
    ∃ z t y, Runs w p ω (returning r f args) st (.returned y) z t ∧
      (t : ℝ≥0∞) + 1 ≤ T + ((argsSize args+4:ℕ):ℝ≥0∞) ∧
      z.pos = st.pos+q ∧ ret y ∧ Owned w hf (post y) z := by
  obtain ⟨z,t,y,hr,ht,hz,hy,hy',hpost⟩ := h r hw hv ho he
  have h' : Runs w p ω (.ret (.reg r)) z (.returned y) z 2 :=
    runs_ret_iff.mpr ⟨y, Expr.eval_reg_of_eq (by rw [hy,Function.update_self]),rfl,rfl,rfl⟩
  refine ⟨z,_,y,runs_seq_iff.mpr (.inr ⟨_,_,_,hr,h',rfl⟩),?_,hz,hy',hpost⟩
  rw [show t+2+1=t+3 by omega,Nat.cast_add,Nat.cast_add,←add_assoc,add_assoc (t:ℝ≥0∞)]
  convert add_le_add_left ht ((4:ℕ):ℝ≥0∞) using 2
  norm_num

theorem cell {x y : ℕ} (ho : Owned w hf ((x ↦ y) * P) st) : st.mem x = y := by
  obtain ⟨_,⟨_,b,_,_,_,rfl,_,⟨rfl,_⟩,_⟩,_,hin,_⟩ := ho
  exact hin x y (Heap.union_apply_of_some (Heap.union_apply_of_some (Heap.single_apply_self _ _)))

theorem extract {ι : Type*} {q : ι → Assn} (ho : Owned w hf (⨆ i, q i) st) :
    ∃ i, Owned w hf (q i) st := by
  obtain ⟨a,ha,hrest⟩ := ho
  obtain ⟨i,hi⟩ := (Assn.iSup_apply _ _ _).mp ha
  exact ⟨i,a,hi,hrest⟩

theorem drop {Q : Assn} (ho : Owned w hf (P*Q) st) (hQ : Flat Q) : Owned w hf P st := by
  obtain ⟨_,⟨a,b,ca,cb,hab,rfl,hc,ha,hb⟩,hd,hin,hok⟩ := ho
  have := hQ hb
  have hx := Heap.disjoint_union_left.mp hd
  obtain ⟨hi,hi'⟩ := (Heap.in_union hd).mp hin
  exact ⟨a,by rwa [show (0:ℤ) = ca by omega],hx.1,(Heap.in_union hx.1).mpr
    ⟨((Heap.in_union hab).mp hi).1,hi'⟩,(Heap.addrOk_union.mp hok).1⟩

theorem split_tail {x : ℕ} (h : x < 2^w) : tail w x = (x ↦ 0) * tail w (x+1) := by
  unfold tail
  rw [show 2^w-x = (2^w-(x+1))+1 by omega,Assn.free_succ]

end GraphicMI.Ram.Fresh.Driver
