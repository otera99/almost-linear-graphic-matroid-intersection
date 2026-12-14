module

public import GraphicMI.Ram.FreshTrace
public import GraphicMI.Ram.OwnedFrame

/-!
# Interface to one random unit-profit split

The local graph and its numbering have been fixed before the read. A
call consumes the section of the stream specified by the sampler and
leaves two compact requests. Only the caller's immutable environment is
needed across calls. The caller may frame any other part of its heap.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh.Driver
open WordRAM WordRAM.Sep TrialSetup CentroidRoots
open scoped ENNReal

variable {N b A d w m n : ℕ}

def tail (w x : ℕ) := Assn.free x (2^w-x)

noncomputable def input {G : LGraph (Fin n) (Fin m)} (X : Source G N)
    (id : Fin m → ℕ) (mp x : ℕ) :=
  let slot := x+3*mp
  Assn.list x (Child.data id) * (slot ↦ m) *
    (Assn.list (x+m) (srcCells G) * Assn.list (x+m+m) (dstCells G) *
    (slot+1 ↦ (selected G m).card) * Assn.list (slot+1+1) (CentroidRoots.bits (selected G m)).toList *
    Assn.list (slot+1+1+m) (column n X.roots))

def ticket (m : ℕ) {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ N) : Query N :=
  ⟨.split m,k/2,k-k/2,by omega,by omega,by omega,by omega⟩

/-- `Q,c` select the flow implementation. `p,f` select the actual call.
`D` bounds one allocation, `J` is the number of allocations available
and `B` is the allowance for one complete sampled split. -/
def Node (s : Settings N b d w) (A : ℕ) (Q : Program) (c : ℕ)
    (p : Program) (f env : ℕ) (P : Assn) (M D J B : ℕ) (T : ℝ≥0∞) : Prop :=
  ∀ {m n k mp x out j : ℕ} {G : LGraph (Fin n) (Fin m)} (X : Source G N)
    (id : Fin m → ℕ) (hid : ∀ i, id i < M) (hm : m ≤ mp) (hmp : mp ≤ N)
    (hx : x+Child.space mp < 2^w) (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (hk : 2 ≤ k) (hu : k ≤ N) (hj : j+B ≤ J) (ho : out ≤ frontier N D j)
    {st : State} {args : List Expr} {hf : Heap} {q : ℕ} {τ : Tape b A (ticket m hk hu)}
    {ω : Bits} (r : ℕ),
    WordsOk w st →
    evalArgs w st args = some [env,k,mp,x,n,out] →
    Owned w hf (P * input X id mp x * tail w out) st →
    (s.sampler A (ticket m hk hu)).read (skipBits st.pos ω) = some (q,τ) →
    let I := X.splitRun Q c (by omega : 0 < k/2) (by omega : 0 < k-k/2)
      hn (fun _ => 1) b A τ
    ∃ z t y, Runs w p ω (.call r f args) st .normal z t ∧
      (t : ℝ≥0∞) ≤ s.bill A (ticket m hk hu) (skipBits st.pos ω) +
        T * ((m+1:ℕ):ℝ≥0∞) + argsSize args ∧
      z.pos = st.pos+q ∧ z.regs = Function.update st.regs r y ∧
      y ≤ frontier N D (j+B) ∧ out+Child.bothSpace m < 2^w ∧
      Owned w hf (P * Child.both G G I.toLeft I.toRight id out * tail w y) z

end GraphicMI.Ram.Fresh.Driver
