module

public import GraphicMI.Ram.PriceSampleOrdinary

/-! Independent of the read length and of the accepted solution, one
deterministic charge works for every finite tape. The remaining charge
is exactly the sampling cost covered by the expectation and tail bound. -/

@[expose] public section
namespace GraphicMI.Ram.PriceLink
open WordRAM CentroidRoots TrialSetup TrialDraw Sampling FlowDriver
open scoped ENNReal

set_option synthInstance.maxSize 8192

variable {M m n r N b A W d j e ℓ k D D' c c' f : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    {p Q Q' : Program}
    {X : Source G N} {Y : Source H N} {v : Ptr} {u : TrialAddr}
    {w : Fin M → ℤ} {id : Fin m → Fin M} {τ : AlgorithmTape (Fin m) N b A}

theorem SampleRun.mono {result : Option (Certified (Fin m))} {t s : ℕ}
    {hr : Nat.clog 2 (perturbRange N b) ≤ W} {hc : Nat.clog 2 (classBudget N) ≤ W}
    (h : SampleRun X Y v u w id τ W d j p f result t hr hc) (hle : t ≤ s) :
    SampleRun X Y v u w id τ W d j p f result s hr hc := by
  unfold SampleRun
  intro L bill st args hf q ω reg hw hargs ho hread
  obtain ⟨z,k,last,hz,hk,hout⟩ := h reg hw hargs ho hread
  exact ⟨z,k,last,hz,hk.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega))),hout⟩

variable (X Y v u w id)

theorem sample_estimate (P : Program) (cw : ℕ) (hN : 2 ≤ N) (hb : 0 < b)
    (ha : ∀ i, (w i).natAbs ≤ A)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W) :
    let L := ordinarySampler (Equiv.refl (Fin m)) hr A hc
    let bill := arrays (Equiv.refl (Fin m)) hr hc (classBudget_pos _) (ordinaryCount N b A)
    let solve := PriceOrder.ordinary (w ∘ id) X Y P cw b A
    Estimate (Attempt.fixed L solve) (Certified.Valid G H (w ∘ id)) bill
      (m+1+(ordinaryCount N b A+1)) (N^b) :=
  (TrialDraw.ordinary (Equiv.refl (Fin m)) hr A hc).estimate
    (PriceOrder.guarantee (w ∘ id) (fun i => ha (id i)) X Y P cw hN hb)
    (hN.trans (Nat.le_pow hb))

theorem uniform_sample (hp : p.HasAt f (sampleCode Q Q' c c' f))
    (hQ : Q.IsDeterministic) (hQ' : Q'.IsDeterministic)
    (h : Reduction.Allowance Q c D N b e ℓ δ)
    (hprice : PriceOrder.Allowance Q' c' D' N b e ℓ δ)
    (hA : A ≤ N^e) (ha : ∀ i, (w i).natAbs ≤ A)
    (hd : 19 ≤ d) (hD : D ≤ d) (hD' : D' ≤ d) (he : e ≤ d)
    (hw : (k+d+1)*Ram.bits N ≤ W) (hj : j+3*(trialRounds N b A-1)+8 ≤ (N+2)^k)
    (hlo : (scale d+1)*Ram.bits N ≤ W) (hhi : W ≤ Ram.bits N / 4000 * Ram.bits N)
    (hparams : TrialParams.width N b e ≤ W) (hv : v.Valid m W)
    (hslots : v.base+m+ordinaryCount N b A < 2^W) (hstart : u.start ≤ frontier N d j)
    (hr : Nat.clog 2 (perturbRange N b) ≤ W) (hc : Nat.clog 2 (classBudget N) ≤ W) :
    let solve := PriceOrder.ordinary (w ∘ id) X Y (prog Q c) (scale D+4) b A
    ∃ t : ℕ, (∀ τ, SampleRun X Y v u w id τ W d j p f (solve τ) t hr hc) ∧
      Real.log ((N : ℝ)+2)^ℓ * (t : ℝ) ≤ 808*(m+1 : ℝ)*((N : ℝ)+2)^δ := by
  intro solve
  choose cost hcst hbound using fun τ =>
    sample_ordinary X Y v u w id hp hQ hQ' h hprice hA ha hd hD hD' he hw hj hlo hhi
      hparams hv hslots hstart τ hr hc
  obtain ⟨τ,_,hmax⟩ := Finset.exists_max_image Finset.univ cost Finset.univ_nonempty
  exact ⟨cost τ,fun σ => SampleRun.mono (hcst σ) (hmax σ (Finset.mem_univ _)),hbound τ⟩

end GraphicMI.Ram.PriceLink
