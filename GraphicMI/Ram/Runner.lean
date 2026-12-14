module

public import GraphicMI.Ram.Encoding
public import WordRAM.Link
public import WordRAM.Exec
import Mathlib.Tactic.Ring

/-! Use WordRAM's verified runner as a procedure of a larger program.
The host word size suffices for polynomially many fresh workspaces. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM MinCostFlow

/-- The next free address after j allocations, with a uniform upper bound
on the word size of every embedded computation. Each allocation
covers the encoded input and the entire runner workspace. -/
def frontier (N D j : ℕ) := j * (2^(D * bits N) * 2)

theorem advance_encoded {N D j h w len : ℕ} (hh : h ≤ frontier N D j) (hw : w ≤ D * bits N)
    (hlen : len < 2^w) :
    h + len + 1 + 2^w ≤ frontier N D (j+1) := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  rw [frontier, Nat.succ_mul]
  unfold frontier at hh
  omega

theorem advance {N D j h w : ℕ} (hh : h ≤ frontier N D j) (hw : w ≤ D * bits N) :
    h + 1 + 2^w ≤ frontier N D (j+1) :=
  advance_encoded hh hw (Nat.two_pow_pos w)

/-- Polynomially many disjoint allocations fit in logarithmic host words.
The length includes every word written by the encoder. -/
theorem room_encoded {N D j r h w len W : ℕ}
    (hi : (r+D+1)*bits N ≤ W)
    (hj : j + 2 ≤ (N+2)^r) (hh : h ≤ frontier N D j) (hw : w ≤ D * bits N) :
    len < 2^w → h + len + 2 ^ (w+1) + 2 ≤ 2 ^ W := by
  intro hlen
  have hp : 1 ≤ 2^(D * bits N) := Nat.one_le_two_pow
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  calc
    _ ≤ (j+2) * (2^(D * bits N) * 2) := by
      rw [pow_succ, Nat.add_mul]
      unfold frontier at hh
      omega
    _ ≤ 2^(r * bits N) * 2^(D * bits N + 1) :=
      Nat.mul_le_mul (hj.trans (below N r)) (by rw [pow_succ])
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      refine le_trans ?_ hi
      rw [Nat.add_mul,Nat.add_mul,one_mul]
      have : 0 < bits N := Nat.succ_pos _
      omega

theorem room {N D j r h w : ℕ} {input : List ℕ}
    (hi : N ≤ input.length + input.foldr max 0)
    (hj : j + 2 ≤ (N+2)^r) (hh : h ≤ frontier N D j) (hw : w ≤ D * bits N) :
    h + 2 ^ (w+1) + 2 ≤ 2 ^ wordSize (r + D + 1) input := by
  have hL : bits N ≤ Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) _
  exact room_encoded (Nat.mul_le_mul_left _ hL) hj hh hw (Nat.two_pow_pos w)

def runnerCost (Q : Program) (c t : ℕ) (x : List ℕ) (args : List Expr) :=
  argsSize args + runnerScale Q * (t + x.length + wordSize c x + 1) + 1

/-- The actual .call statement preserves all lower addresses and returns
the output length, its payload, and the new heap pointer. -/
theorem embedded_call {Q p : Program} {c t w b r a h : ℕ} {st : State}
    {x out : List ℕ} {ω : ℕ → Bool} {args : List Expr}
    (hp : p.HasAt b (runner Q c b))
    (ha : evalArgs w st args = some [a,x.length,h])
    (hfree : a + x.length ≤ h) (hs : ListAt st.mem a x)
    (hz : ZeroFrom st.mem h) (hw : h + 2^(wordSize c x + 1) + 2 ≤ 2^w)
    (hr : ∀ σ, RunsTo (wordSize c x) Q x σ out t) :
    ∃ st' t', Runs w p ω (.call r b args) st .normal st' t' ∧
      st'.regs = Function.update st.regs r (h + 1 + 2^wordSize c x) ∧
      st'.mem h = out.length ∧ ListAt st'.mem (h+1) out ∧
      (∀ i < h, st'.mem i = st.mem i) ∧ ZeroFrom st'.mem (h + 1 + 2^wordSize c x) ∧
      t' ≤ runnerCost Q c t x args := by
  obtain ⟨body,o,u,s,proc,run,ret,len,payload,frame,zero,time⟩ :=
    runner_spec hp hfree rfl hs hz hw (hr (subBits w (wordSize c x) st.pos ω))
  have hstart : startState [a,x.length,h] st.mem st.pos =
      {st with regs := fun i => ([a,x.length,h] : List ℕ).getD i 0} := by cases st; rfl
  rw [hstart] at run
  exact ⟨{u with regs := Function.update st.regs r o.value}, argsSize args + s + 1,
    runs_call_iff.mpr ⟨_,body,o,u,s,ha,proc,run,rfl,rfl,rfl⟩,
    by simp [ret],len,payload,frame,zero,
    Nat.add_le_add_right (Nat.add_le_add_left time _) _⟩

end GraphicMI.Ram
