module

public import GraphicMI.Ram.PackMemory
public import GraphicMI.Ram.PackCode

/-! The root uses the original objective and the same local presentation
as the adaptive search, even when its representative table differs. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup FlowDriver Fresh
open Fresh.Driver (Call Machine)
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2800000

variable {m n N b d ℓ w A f c D k j q : ℕ} {δ : ℝ} {p Q : Program} {σ : Bits}
    (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (x : Addr)
    (hm : m+m ≤ N) (hk : 2 ≤ k) (hu : k ≤ N)

theorem root (s : Settings N b d w) (h : ForestRound.Ready Q c D N b d ℓ w δ)
    (hp : p.HasAt f (ScaledTrial.Node.code Q c f)) (hQ : Q.IsDeterministic)
    (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A)
    (hj : j+ScaledTrial.Node.stride N b A ≤ (N+2)^4)
    (hx : x.out m k < 2^w) (ho : x.out m k ≤ frontier N (ForestRound.exponent D) j)
    (τ : Tape b A ((localGraph G hm).ticket hk hu))
    (ht : (s.sampler A ((localGraph G hm).ticket hk hu)).read σ = some (q,τ)) :
    let L := localGraph G hm
    let I := L.result (prog Q c) (scale D+4) hk hu a τ
    Call w p (f+1) (ScaledTrial.Node.params (x.place m k) k L.n) σ q
      (s.bill A (L.ticket hk hu) σ + ScaledTrial.Node.charge N b w ℓ δ * ((L.m+1:ℕ):ℝ≥0∞))
      (initialized G a x N b A k w)
      (fun y => y ≤ frontier N (ForestRound.exponent D) (j+ScaledTrial.Node.stride N b A) ∧
        x.out m k+Child.bothSpace L.m < 2^w)
      (fun y => verifying G x I.toLeft I.toRight N b A k w y *
        (input G a x * Assn.list (x.hdr m k) [N,b,A,x.sg,x.sz])) := by
  intro L I st args hf ω r hw hv hmem hσ
  have hsize : m ≤ N := by omega
  obtain ⟨X,hX⟩ := Driver.extract (hmem.mono (isolate G a x hsize))
  obtain ⟨hf',hin,back⟩ := hX.split (flat_active G a x X)
  have he : x.hdr m k+4 < 2^w := by unfold Addr.out Addr.root Addr.mask at hx; omega
  have hn : ∀ i, ((-a) i).natAbs ≤ A := fun i => by simpa using ha i
  obtain ⟨z,t,last,hr,hcost,hpos,hregs,hret,hpost⟩ := ScaledTrial.Node.invoke s h hp hQ
    (x.place m k) X (-a) (Labels G) true hA hn he (Normalize.live_le G G) hsize
    hx L.size hk hu hj ho τ ht (ω := ω) r hw hv hin hσ
  refine ⟨z,t,last,hr,hcost,hpos,hregs,hret,?_⟩
  have heq : I = X.splitRun (prog Q c) (scale D+4) (by omega : 0 < k/2) (by omega : 0 < k-k/2)
      L.size (scores (-a) (Labels G) true) b A τ := by
    have hscore : scores (-a) (Labels G) true = a ∘ L.ix := by
      funext i
      simp only [scores,Perturb.score,ite_true,Pi.neg_apply,neg_neg]
      rfl
    rw [hscore]
    exact L.result_eq _ _ _ _ _ _ X
  rw [← heq] at hpost
  dsimp only
  apply (back hpost).mono
  exact le_of_eq (reframe (w := w) (N := N) (b := b) (A := A) (k := k) G a x I.toLeft I.toRight last)

end GraphicMI.Ram.PackTrial
