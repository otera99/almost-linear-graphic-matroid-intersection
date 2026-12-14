module

public import GraphicMI.Ram.PackingRootSample
public import GraphicMI.Ram.PackingRootLift
public import GraphicMI.Ram.RawRepeatHeap

/-! One complete raw scaled pair call, including normalization, all
three sampling stages, both recursive executions and validation of
the resulting partitions. Verification starts at the exact bit offset
returned by the pair solver. -/

@[expose] public section

namespace GraphicMI.Ram.PackingRoot

open WordRAM WordRAM.Sep TrialSetup Normalize Fresh FlowDriver
open Fresh.Driver (Machine Call result tail)
open ScaledTrial.Node (stride charge)
open Raw (Addr Src)
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3200000

variable {m n r N b A k l c D ℓ f g j q ans dst : ℕ} {Q : Program} {δ : ℝ}
    {σ : Bits} (C : Machine N b A) (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (x : Addr)

def before (k l ans dst : ℕ) :=
  Raw.before G H a x C.w * (C.P * (ans ↦ 0) * Assn.free dst (2*(k+l)))

noncomputable def after (ans dst : ℕ) (Z : Option (G.DoublePacking H k l)) (last : ℕ) :=
  result C.w C.P ans (Child.status Z) (Machine.pairReceipt Fin.val dst Z) last * Raw.input G H a x

noncomputable def cost (m i k l ℓ : ℕ) (δ : ℝ) (bill : ℝ≥0∞) :=
  bill + C.scale*(Machine.pairUnits N i k l:ℝ≥0∞) +
    ScaledTrial.Node.charge N b C.w ℓ δ * ((i+1:ℕ):ℝ≥0∞) + ((launchCost m i b C.w + 500:ℕ):ℝ≥0∞)

def slots (k l : ℕ) := stride N b A + C.fuel k + C.fuel l

theorem verify_flat (I : Finset (Fin (live G H).card)) (out base ans dst k l : ℕ) :
    Flat (C.P * Child.both (Child.graph G (live G H)) (Child.graph H (live G H))
      I I (name G H) out * tail C.w base * (ans ↦ 0) * Assn.free dst (2*(k+l))) := by
  dsimp only [Child.both,Child.ready,Child.initialized,Child.rootsAt,Fresh.Driver.tail]
  repeat' first | exact C.flat | apply Flat.mul | apply Flat.cell | apply Flat.list | apply Flat.pure |
    (apply Flat.sup; intro)

theorem verify_heap (I : Finset (Fin (live G H).card)) (base ans dst k l : ℕ) :
    output G H a x I N b A C.w base * (C.P * (ans ↦ 0) * Assn.free dst (2*(k+l))) =
    C.P * Child.both (Child.graph G (live G H)) (Child.graph H (live G H))
      I I (name G H) (callAddr x m (live G H).card N b A).out * tail C.w base * (ans ↦ 0) *
      Assn.free dst (2*(k+l)) * Raw.input G H a x := by
  dsimp only [output,Fresh.Driver.tail]
  ac_rfl

theorem verify_post (Z : Option (Pair G H k l)) (last ans dst : ℕ) :
    result C.w C.P ans (Child.status Z) (Machine.pairReceipt (name G H) dst Z) last *
      Raw.input G H a x ≤ after C G H a x ans dst (Z.map (lift G H)) last := by
  have he : Child.status Z = Child.status (Z.map (lift G H)) := by cases Z <;> rfl
  rw [he]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (lift_pair G H Z dst)) le_rfl

variable (X : Src G (live G H) N) (Y : Src H (live G H) N)
    (hn : Fintype.card (Fin (live G H).card ⊕ Fin (live G H).card) ≤ N)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)

noncomputable def tree := C.pairTree X Y hn hk hl uk ul (a ∘ Restrict.index (live G H))

theorem run (h : ForestRound.Ready Q c D N b C.d ℓ C.w δ)
    (hp : C.p.HasAt f (code (C.f+1) g f)) (hs : C.p.HasAt g (ScaledTrial.code Q c g))
    (hQ : Q.IsDeterministic) (hprogram : C.Q = prog Q c) (hc : C.c = scale D+4)
    (hd : C.D = ForestRound.exponent D) (hM : m ≤ C.M) (hm : m ≤ N)
    (hA : A ≤ N^C.d) (ha : ∀ i, (a i).natAbs ≤ A) (hJ : C.J ≤ (N+2)^4)
    (hj : j+slots C k l ≤ C.J) (hx : x.base ≤ frontier N C.D j)
    (hdst : dst+2*(k+l) < 2^C.w) (Z : Option (Pair G H k l))
    (he : read (C.s.sampler A) (tree C G H a X Y hn hk hl uk ul) σ = some (q,Z)) :
    Call C.w C.p f (args x m N b A k l C.env ans dst) σ q
      (cost C m (live G H).card k l ℓ δ (C.charge (tree C G H a X Y hn hk hl uk ul) σ))
      (before C G H a x k l ans dst) (· ≤ frontier N C.D (j+slots C k l))
      (after C G H a x ans dst (Z.map (lift G H))) := by
  let S := live G H
  let out := (callAddr x m S.card N b A).out
  have hname (i) : name G H i < C.M := (Restrict.index S i).isLt.trans_le hM
  obtain ⟨q₀,q₁,τ,T,hread,hq,hcost,hverify⟩ := C.verify_pair X Y hn (name G H) hk hl uk ul
    (a ∘ Restrict.index S) hname he
  obtain ⟨hbody,hlaunch⟩ := links hp
  have hv : j+stride N b A+C.fuel k+C.fuel l ≤ C.J := by simpa only [slots,add_assoc] using hj
  have hj' : j+1 ≤ C.J := by unfold stride at hv; omega
  have hstart : (callAddr x m S.card N b A).start ≤ frontier N C.D (j+1) := by
    rw [hd] at hx ⊢
    exact start_le h hm (live_le G H) hA hx
  have hfit := C.fits hstart hj'
  have hpacket : out+Child.bothSpace S.card < 2^C.w := hfit
  apply Fresh.Driver.call hbody
  intro st hf ω hw hr ho hσ
  obtain ⟨_,hin,back⟩ := ho.split (Raw.before_flat x)
  obtain ⟨X',Y',y,t₁,h₁,hpos,hreg,ht₁,hpre⟩ := enter G H a x ω C.s hA hk hl uk ul
    (ScaledTrial.Node.constant h) hlaunch hm hfit hw hr hin
  have hσ' : skipBits y.pos ω = σ := by rwa [hpos]
  obtain ⟨y',t₂,last,h₂,ht₂,hpos',hfront,heval,hpacket'⟩ := run_sample C G H a x X X' Y Y'
    hk hl uk ul h hs hQ hprogram hc hd hA ha (hj'.trans hJ) hstart hfit τ
    (ω := ω) (q := q₀) (by rw [hσ']; exact hread) (h₁.wordsOk hw).1 hreg hpre
  rw [hσ'] at ht₂
  have hmem := back hpacket'
  rw [verify_heap] at hmem

  have hu : skipBits y'.pos ω = skipBits q₀ σ := by rw [hpos',← offset_add,hσ']
  obtain ⟨z,t₃,v,h₃,ht₃,hpos'',hreg'',hlast,hfinal⟩ :=
    (Call.frame (hverify (ans := ans) hpacket hdst hfront hv) (verify_flat C G H _ _ _ _ _ _ _) (Raw.input G H a x)) 18
      (h₂.wordsOk (h₁.wordsOk hw).1).1 heval hmem hu
  obtain ⟨hseq,hposf⟩ := glue h₁ h₂ h₃ hreg'' hpos hpos' hpos'' hq
  refine ⟨z,_,v,hseq,body_cost ht₁ ht₂ ht₃ hcost,hposf,?_,hfinal.mono (verify_post C G H a x Z v ans dst)⟩
  simpa only [slots,add_assoc] using hlast

end GraphicMI.Ram.PackingRoot
