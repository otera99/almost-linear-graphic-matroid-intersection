module

public import GraphicMI.Ram.RawRepeatHeap
public import GraphicMI.Ram.RepeatBudget
import Mathlib.Tactic.Linarith

/-!
# Executable restart for ordinary weighted graphic matroid intersection

Inputs contain four header words, four endpoint columns, and signs and
magnitudes of the negated objective. Only endpoint names appearing in
the input need to fit in words. The program uses no table indexed by the
possibly much larger number of isolated vertices.
-/

@[expose] public section
namespace GraphicMI.Ram.Raw

open WordRAM TrialDraw Sampling
open scoped ENNReal

variable {n r m N b A D e γ W t s : ℕ} {Q Q' : Program}
  {a : Fin m → ℤ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}

def Names (G : LGraph (Fin n) (Fin m)) (N e : ℕ) :=
  ∀ i, (G.src i).val ≤ (N+2)^(e+1) ∧ (G.dst i).val ≤ (N+2)^(e+1)

theorem Names.mono {M : ℕ} (h : Names G M e) (hle : M ≤ N) : Names G N e := by
  have hp := Nat.pow_le_pow_left (Nat.add_le_add_right hle 2) (e+1)
  exact fun i => ⟨(h i).1.trans hp,(h i).2.trans hp⟩

theorem size_mem : N ∈ inputWords G H a N b A := by simp [inputWords]

theorem length_le (hm : m ≤ N) : (inputWords G H a N b A).length ≤ 8*(N+2) := by
  rw [inputWords_length]; omega

theorem values_le (hG : Names G N e) (hH : Names H N e)
    (hm : m ≤ N) (hb : b ≤ N) (hA : A ≤ N^e) (ha : ∀ i, (a i).natAbs ≤ A) :
    ∀ v ∈ inputWords G H a N b A, v ≤ (N+2)^(e+1) := by
  have hN : N+2 ≤ (N+2)^(e+1) := Nat.le_self_pow (by omega) _
  have hA' := hA.trans ((Nat.pow_le_pow_left (show N ≤ N+2 by omega) e).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  intro v hv
  simp only [inputWords,cells,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    srcCells,dstCells,Perturb.signs,Perturb.mags,List.mem_ofFn] at hv
  rcases hv with (rfl | rfl | rfl | rfl) |
    (((((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · omega
  · omega
  · omega
  · exact hA'
  · exact (hG i).1
  · exact (hG i).2
  · exact (hH i).1
  · exact (hH i).2
  · unfold Perturb.sign; split <;> omega
  · simpa using (ha i).trans hA'

namespace Entry

open Expr (reg const load bin)

def num := load (const 0)
def ptr (i : ℕ) := bin .add (const 4) (bin .mul (const i) num)

def args : List Expr :=
  [num,const 4,ptr 1,ptr 2,ptr 3,ptr 4,ptr 5,reg 1,load (const 1),load (const 2),load (const 3)]

def len := bin .mul (const 3) num

def first (D : ℕ) := Repeat.entry D 1 (.call 3 2 args) len

def prog (Q Q' : Program) (c c' D : ℕ) : Program :=
  ⟨[first D,copyWords] ++ code Q Q' c c' 2⟩

theorem linked (Q Q' : Program) (c c' D : ℕ) :
    (prog Q Q' c c' D).HasAt 2 (code Q Q' c c' 2) :=
  Program.hasAt_append_right (l₁ := [first D,copyWords]) (Program.hasAt_self _)

theorem copy (Q Q' : Program) (c c' D : ℕ) :
    (prog Q Q' c c' D).HasAt 1 [copyWords] :=
  Program.hasAt_append_mid [first D] [copyWords] _

theorem eval (hs : 4+6*m < 2^W) (hw : 5 < 2^W) {st : State}
    (h : ListAt st.mem 0 (inputWords G H a N b A)) :
    evalArgs W st args = some ((layout m (st.regs 1)).args m N b A) ∧
      len.eval W st = some (3*m) := by
  have cn {k : ℕ} (hk : k ≤ 5) := Expr.eval_const (st := st) (hk.trans_lt hw)
  have h0 : num.eval W st = some m :=
    Expr.eval_load_of_eq (cn (by decide : 0 ≤ 5)) (h 0 (by simp))
  have h1 : (load (const 1)).eval W st = some N :=
    Expr.eval_load_of_eq (cn (by decide)) (h 1 (by simp; omega))
  have h2 : (load (const 2)).eval W st = some b :=
    Expr.eval_load_of_eq (cn (by decide)) (h 2 (by simp; omega))
  have h3 : (load (const 3)).eval W st = some A :=
    Expr.eval_load_of_eq (cn (by decide)) (h 3 (by simp; omega))
  have hptr (i : ℕ) (hi : i ≤ 5) : (ptr i).eval W st = some (4+i*m) := by
    have := Nat.mul_le_mul_right m hi
    exact Expr.eval_add (cn (by decide)) (Expr.eval_mul (cn hi) h0 (by omega)) (by omega)
  refine ⟨?_,Expr.eval_mul (cn (by decide)) h0 (by omega)⟩
  simp [args,evalArgs,h0,h1,h2,h3,hptr 1 (by decide),hptr 2 (by decide),hptr 3 (by decide),
    hptr 4 (by decide),hptr 5 (by decide),cn (by decide : 4 ≤ 5),Expr.eval_reg,layout,Addr.args]

theorem overhead (hm : m ≤ N) :
    argsSize args + Repeat.overhead (inputWords G H a N b A) len ≤ 1000*(N+2) := by
  have ha : argsSize args ≤ 100 := by decide
  have hl : len.size ≤ 10 := by decide
  rw [Repeat.overhead,inputWords_length]
  omega

variable {c c' : ℕ} {valid : Certified (Fin m) → Prop} {δ : ℝ}

/-- Finite, non-asymptotic form. The layout, slot count, word size,
time slack and sampler bounds are all explicit premises. -/
theorem verified (hc : 1 ≤ γ) (hd : 4 ≤ D) (hm : m ≤ N) (hN : 2 ≤ N)
    (hslots : 1 + block D*(1+3*(trialRounds N (b+1) A-1)+6) ≤ (N+2)^1)
    (hL : 1000 ≤ ((N:ℝ)+2)^(δ/2))
    (hall : ∀ j ≤ envelope N (trialRounds N (b+1) A), Allowance N b j δ)
    {R : Attempt (Certified (Fin m))} {bill : Sampling.Cost}
    (hest : Estimate R valid bill ((Normalize.live G H).card+1+(ordinaryCount N (b+1) A+1))
      (N^(b+1)))
    (ht : ((t+50*((Normalize.live G H).card+1+(ordinaryCount N (b+1) A+1)) : ℕ) : ℝ) ≤
      (m+1:ℝ)*((N:ℝ)+2)^(δ/2))
    (hr : Trial G H a (prog Q Q' c c' D) 2 (wordSize γ (inputWords G H a N (b+1) A))
      N (b+1) A D R bill t) :
    let xs := inputWords G H a N (b+1) A
    Repeat.Guarantee (wordSize γ xs) (prog Q Q' c c' D) xs
      (fun x => PriceLink.buffer A (some x)) valid
      (Repeat.limit N δ) (Repeat.limit N δ) ((N^b:ℕ):ℝ≥0∞)⁻¹ := by
  let xs := inputWords G H a N (b+1) A
  let W := wordSize γ xs
  have room := Repeat.room (xs := xs) size_mem (length_le hm) hc hd (by omega) hslots
  have hs : 4+6*m < 2^W := by simpa [xs] using room.width
  have hw : 5 < 2^W := lt_of_le_of_lt (by unfold block degree; omega) room.count
  refine Repeat.fast (hr.step (args := args) (len := len)
    (fun _ _ h => (eval hs hw h).1) (fun _ _ h => (eval hs hw h).2))
    room (copy _ _ _ _ _) rfl hest hN hL hm (overhead hm) ht (hall _ ?_)
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ordinaryCount] using
    fixed_envelope (R := trialRounds N (b+1) A) ((Normalize.live_le G H).trans hm)

end Entry
end GraphicMI.Ram.Raw
