module

public import GraphicMI.Ram.NodeEnter
public import GraphicMI.Ram.NodeBudget
public import GraphicMI.Ram.FreshMachine

/-! Weighted and unit-profit nodes share the same solver instructions.
An arbitrary stream offset is allowed for each invocation. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Node
open WordRAM WordRAM.Sep TrialSetup CentroidRoots FlowDriver
open scoped ENNReal

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4700

variable {p Q : Program} {c D N b d ℓ w f j k m n M A : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {σ : Bits} {q : ℕ}

theorem node_cost {bill : ℝ≥0∞} {t t₁ t₂ : ℕ} {flip : Bool}
    (ht : Real.log ((N:ℝ)+2)^ℓ * (t:ℝ) ≤ (m+1:ℝ)*((N:ℝ)+2)^δ)
    (h₁ : t₁ ≤ headerTime b w + 81)
    (h₂ : (t₂:ℝ≥0∞) ≤ bill + ((splitTime m+t+100+argsSize (Arg.call flip):ℕ):ℝ≥0∞)) :
    ((t₁+(t₂+2+1)+1:ℕ):ℝ≥0∞)+1 ≤ bill + charge N b w ℓ δ * ((m+1:ℕ):ℝ≥0∞) := by
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,show t₁+(t₂+2+1)+1+1 = t₂+(t₁+5) by omega,Nat.cast_add]
  refine (add_le_add h₂ le_rfl).trans ?_
  rw [add_assoc,← Nat.cast_add]
  refine add_le_add le_rfl (charge_bound ht ?_)
  have := Arg.call_size flip
  rw [Nat.mul_succ,Nat.add_mul]
  unfold splitTime
  omega

theorem invoke (s : Fresh.Settings N b d w) (h : ForestRound.Ready Q c D N b d ℓ w δ)
    (hp : p.HasAt f (code Q c f)) (hQ : Q.IsDeterministic)
    (z : Place) (X : Source G N) (a : Fin M → ℤ) (id : Fin m → Fin M) (flip : Bool)
    (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A)
    (he : z.env+4 < 2^w) (hm : m ≤ z.mp) (hmp : z.mp ≤ N)
    (hx : z.x+Child.space z.mp < 2^w) (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N)
    (hk : 2 ≤ k) (hu : k ≤ N) (hj : j+stride N b A ≤ (N+2)^4)
    (ho : z.out ≤ frontier N (ForestRound.exponent D) j)
    (τ : Fresh.Tape b A (Fresh.Driver.ticket m hk hu))
    (htape : (s.sampler A (Fresh.Driver.ticket m hk hu)).read σ = some (q,τ)) :
    let I := X.splitRun (prog Q c) (scale D+4) (by omega : 0 < k/2) (by omega : 0 < k-k/2)
      hn (scores a id flip) b A τ
    Fresh.Driver.Call w p (f+flip.toNat) (params z k n) σ q
      (s.bill A (Fresh.Driver.ticket m hk hu) σ + charge N b w ℓ δ * ((m+1:ℕ):ℝ≥0∞))
      (environment z.env z.sg z.sz N b A a *
        Fresh.Driver.input X (fun i => (id i).val) z.mp z.x * Fresh.Driver.tail w z.out)
      (fun y => y ≤ frontier N (ForestRound.exponent D) (j+stride N b A) ∧ z.out+Child.bothSpace m < 2^w)
      (fun y => environment z.env z.sg z.sz N b A a *
        Child.both G G I.toLeft I.toRight (fun i => (id i).val) z.out * Fresh.Driver.tail w y) := by
  intro I
  obtain ⟨hnode,hhead,htrial⟩ := parts hp
  obtain ⟨L,hs⟩ := local_bounds h z hA he hm hmp hx hu hj ho
  have hb : z.out+Child.bothSpace m < 2^w := by
    have := L.finish
    rw [Child.bothSpace_eq]
    unfold Place.finish Place.base Place.hdr at this
    omega
  have hv := split_valid (z.ptr m) (m := m) (t := Sampling.rounds N b A)
    (Nat.lt_of_succ_lt L.finish)
  obtain ⟨t,ht,htime⟩ := Split.sampled X (z.trial m N b A) (z.scratch m N b A) a id flip
    s h htrial hQ hA ha (by omega : 0 < k/2) (by omega : 0 < k-k/2)
    (by omega) (by omega) hn (by unfold stride at hj; omega : j+1 ≤ (N+2)^4)
    hv.1 hv.2 hs hb τ
  apply Fresh.Driver.call (hnode flip)
  intro st hf ω hw hregs hmem hσ
  have hr : Regs z k n st := by constructor <;> rw [hregs] <;> rfl
  obtain ⟨y,t₁,h₁,hpos,hcost,hargs,hworking⟩ := enter z X a id s hhead hA hk hu L hr hw hmem flip ω
  obtain ⟨hf',hin,back⟩ := hworking.split (flat_pre z X a id)
  have hσ' : skipBits y.pos ω = σ := by rwa [hpos]
  obtain ⟨y',t₂,last,h₂,hcost',hpos',hregs',hl,hresult⟩ := ht (ω := ω) 6
    (Runs.wordsOk h₁ hw).1 hargs hin (by rw [hσ']; exact htape)
  rw [hσ'] at hcost'
  have hret : Runs w p ω (.ret (.reg 6)) y' (.returned last) y' 2 := by
    refine runs_ret_iff.mpr ⟨last,?_,rfl,rfl,rfl⟩
    simp [Expr.eval,hregs']
  refine ⟨y',t₁+(t₂+2+1)+1,last,?_,node_cost htime hcost hcost',by rwa [hpos] at hpos',
    ⟨?_,hb⟩,restore z a id (back hresult)⟩
  · exact runs_seq_iff.mpr (.inr ⟨_,_,_,h₁,runs_seq_iff.mpr (.inr ⟨_,_,_,h₂,hret,rfl⟩),rfl⟩)
  · rw [stride,← Nat.add_assoc]
    exact hl

end GraphicMI.Ram.ScaledTrial.Node
