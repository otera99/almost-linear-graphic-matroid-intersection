module

public import GraphicMI.Ram.FlowCall
public import GraphicMI.Ram.FlowData
public import WordRAM.Sep.BridgeRunner

/-! A single call site for encoding an instance, running an external solver
in its private address space, and unpacking the resulting nonnegative flow. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

wram_def runNetwork (en sl rd : ℕ) (src,dst,n,b) {
  stop := en(src,b,n)
  next := sl(b,stop-b,stop)
  z := rd(stop+2,1 <<< mem[b],mem[b+2],dst)
  return next
}

def networkSpec (w c : ℕ) (I : Instance) (xs : List ℕ) : Spec (List ℕ) where
  pre ys args := ⨆ (src : ℕ) (dst : ℕ) (b : ℕ),
    ⌜args = [src,dst,(fields I).length,b] ∧ ys.length = I.m ∧
      src + (fields I).length*3 < 2^w ∧
      b + I.encode.length + 2^(wordSize c I.encode + 1) + 2 ≤ 2^w⌝ *
    Assn.list src (Field.rows (fields I)) * Assn.list dst ys *
    Assn.free b (2^w-b)
  post _ args v := ⨆ (src : ℕ) (dst : ℕ) (b : ℕ),
    ⌜args = [src,dst,(fields I).length,b] ∧ v = b+I.encode.length+1+2^wordSize c I.encode⌝ *
    Assn.list dst xs * Assn.free v (2^w-v)

theorem open_output {I : Instance} {out xs : List ℕ} (h : ℕ) (ho : Readback I out xs) :
    Assn.seq h out = (h ↦ out.length) * ((h+1) ↦ 1) *
      Assn.list (h+2) (flowWords I.limbWidth xs) := by
  rw [Assn.seq,ho.1,Assn.list_cons,mul_assoc]

set_option maxHeartbeats 1400000 in
theorem Hosted.runNetwork_meets {Q p : Program} {c D N time w : ℕ} {args : List Expr}
    {I : Instance} {out xs : List ℕ} (host : Hosted Q c D N args I out time)
    (hx : Readback I out xs) (hw : w ≤ bits N / 4000 * bits N)
    (hu : I.maxCapacity < 2^w) (hk : 2^I.limbWidth < 2^w)
    {f en sl rd cnt lg bl emit one wr r : ℕ}
    (hp : p.procs[f]? = some (runNetwork en sl rd))
    (hen : p.procs[en]? = some (encodeInstance cnt lg emit))
    (hcnt : p.procs[cnt]? = some (countBits lg))
    (hl : p.procs[lg]? = some (log2 bl)) (hb : p.procs[bl]? = some bitLength)
    (he : p.procs[emit]? = some (emitAll one)) (ho : p.procs[one]? = some (writeField wr))
    (hr : p.procs[wr]? = some writeInt)
    (hsl : p.HasAt sl (runner Q c sl))
    (hrd : p.procs[rd]? = some (readFlow r)) (hr' : p.procs[r]? = some readNat) :
    Meets w p f ((networkSpec w c I xs).withCost fun _ _ => time - 32) := by
  obtain ⟨hav,_,⟨t,hrun,_,ht⟩,_⟩ := host
  have hc := positive_constant (hrun (fun _ => false))
  have hout := (hrun (fun _ => false)).length_lt fun _ hy => lt_two_pow_wordSize_of_mem hc hy
  have henc := encodeInstance_meets (w := w) hen hcnt hl hb he ho hr
  have hsub := runner_meets (w := w) (T := fun _ => t) (Good := fun _ y => y = out) hc hsl
  have hread := readFlow_meets (w := w) (d := w) (k := I.limbWidth) hrd hr'
  have hgood : ∀ ω : ℕ → Bool, ∃ y s, RunsTo (wordSize c I.encode) Q I.encode ω y s ∧
      s ≤ t ∧ y = out := fun ω => ⟨out,t,hrun ω,le_rfl,rfl⟩
  have hi : 3 ≤ I.encode.length := by simp [Instance.encode]
  have hlen := hx.2.1
  have hsize : out.length = (flowWords I.limbWidth xs).length + 1 := by rw [hx.1]; rfl
  have hwidth : 1 ≤ I.limbWidth := Nat.succ_pos _
  have hsh : 1 <<< I.limbWidth = 2^I.limbWidth := by simp [Nat.shiftLeft_eq]
  have hxs := hx.ready hu
  have h₀ : I.encode[0]'(by omega) = I.limbWidth := rfl
  have h₂ : I.encode[2]'(by omega) = I.m := rfl
  have htime := hav.2 w hw
  unfold chargeTime runnerCost at ht
  unfold readTime at htime
  sep_enter ys with hy hsrc hroom
  rw [pow_succ] at hroom
  have hfree : Assn.free b (2^w-b) = Assn.free b I.encode.length *
      Assn.free (b+I.encode.length) (2^w-(b+I.encode.length)) := by
    rw [← Assn.free_add', show I.encode.length + (2^w-(b+I.encode.length)) = 2^w-b by omega]
  sep_apply hfree
  have hroom' : b+I.encode.length + 2^(wordSize c I.encode + 1) + 2 ≤ 2^w := by rwa [pow_succ]
  sep_step from I
  subst_vars
  sep_step from (b,I.encode,b+I.encode.length)
  subst_vars
  sep_apply open_output (b+I.encode.length) hx
  sep_step from (xs,ys)
  sep_run
  · rw [hlen]
    exact ((Assn.noDebt_credits (by omega)).mul ((Assn.noDebt_list _ _).mul
      ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
        (Assn.noDebt_block _ _))))).le_gc
  · rwa [h₀,hsh]

end GraphicMI.Ram
