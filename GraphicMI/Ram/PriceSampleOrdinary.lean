module

public import GraphicMI.Ram.PriceSampleRun

/-! One ordinary trial on a random-bit tape. The probability guarantee
applies to exactly the outcome written to the fixed output buffer. -/

@[expose] public section
namespace GraphicMI.Ram.PriceLink
open WordRAM WordRAM.Sep CentroidRoots TrialSetup TrialDraw Sampling FlowDriver

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {M m n r N b A W d j e ℓ k D D' c c' f : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {p Q Q' : Program}
    (X : Source G N) (Y : Source H N) (v : Ptr) (u : TrialAddr)
    (w : Fin M → ℤ) (id : Fin m → Fin M)

theorem sample_ordinary (hp : p.HasAt f (sampleCode Q Q' c c' f))
    (hQ : Q.IsDeterministic) (hQ' : Q'.IsDeterministic)
    (h : Reduction.Allowance Q c D N b e ℓ δ)
    (hprice : PriceOrder.Allowance Q' c' D' N b e ℓ δ)
    (hA : A ≤ N^e) (ha : ∀ i, (w i).natAbs ≤ A)
    (hd : 19 ≤ d) (hD : D ≤ d) (hD' : D' ≤ d) (he : e ≤ d)
    (hw : (k+d+1)*Ram.bits N ≤ W) (hj : j+3*(trialRounds N b A-1)+8 ≤ (N+2)^k)
    (hlo : (scale d+1)*Ram.bits N ≤ W) (hhi : W ≤ Ram.bits N / 4000 * Ram.bits N)
    (hparams : TrialParams.width N b e ≤ W) (hv : v.Valid m W)
    (hslots : v.base+m+ordinaryCount N b A < 2^W) (hstart : u.start ≤ frontier N d j)
    (τ : AlgorithmTape (Fin m) N b A)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W) :
    let result := PriceOrder.ordinary (w ∘ id) X Y (prog Q c) (scale D+4) b A τ
    ∃ t : ℕ, SampleRun X Y v u w id τ W d j p f result t hr hc ∧
      Real.log ((N : ℝ)+2)^ℓ * (t : ℝ) ≤ 808*(m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro result
  let code := trialCode Q Q' c c' (f+8)
  have hp' : p.HasAt (f+1) (TrialSetup.block (f+1) ++ code) := tail_at hp
  have hs := ordinary_works (head_at hp') (-w) id true (selected G m) (selected H m) v A
    h.1 (fun i => by simpa using (ha i).trans hA) hparams hv hr hc
  obtain ⟨t,ht,hbound⟩ := trial_ordinary X Y (w ∘ id) (Padded.placed (f+8) code)
    h hprice hA (fun i => ha (id i)) hd hD hD' he hw hj hlo hhi τ
  exact ⟨t,sample_run X Y v u w id τ result (prep := f+1) (solve := f+8) hp.head
    (tail_at hp') (trial_no_rand hQ hQ' c c' _) (ht (v.first m) u.costs)
      hslots hstart hr hc hs,hbound⟩

end GraphicMI.Ram.PriceLink
