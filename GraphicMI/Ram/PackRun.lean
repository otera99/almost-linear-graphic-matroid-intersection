module

public import GraphicMI.Ram.PackBounds
public import GraphicMI.Ram.PackEnter

/-! A complete weighted packing trial. The attempt is independent of
the starting address and earlier rejected trials. The verifier starts
at exactly the unused suffix of the root's bit tape. -/

@[expose] public section
namespace GraphicMI.Ram.PackTrial
open WordRAM WordRAM.Sep TrialSetup Fresh FlowDriver ScaledTrial
open Fresh.Driver (Machine Call)
open scoped ENNReal

set_option maxHeartbeats 4500000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 8192

variable {m n N b d ℓ w A f c D k j q : ℕ} {δ : ℝ} {p Q : Program} {σ : Bits}
    (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℤ) (x : Addr)
    (hm : m+m ≤ N) (hk : 2 ≤ k) (hu : k ≤ m)

noncomputable def tree (hu : k ≤ m) (Q : Program) (c D b A : ℕ) :=
  Fresh.pack (prog Q c) (scale D+4) (fixed G N b A) () (localGraph G hm)
    hk (hu.trans ((Nat.le_add_right _ _).trans hm)) a (Nat.clog 2 k-1)

theorem run (h : ForestRound.Ready Q c D N b d ℓ w δ) (hQ : Q.IsDeterministic)
    (hp : p.HasAt f (code Q c f)) (hA : A ≤ N^d) (ha : 1 ≤ A)
    (hw : ∀ i, (a i).natAbs ≤ A) (hslots : 8*(Node.stride N b A+1) ≤ N)
    (hj : j+(N+2)^2 ≤ (N+2)^4)
    (hx : x.base ≤ frontier N (ForestRound.exponent D) j)
    (Z : Option (G.Packed k)) :
    let s : Settings N b d w := ⟨h.allow.1,h.setup⟩
    let t := tree G a hm hk hu Q c D b A
    read (s.sampler A) t σ = some (q,Z) →
    Call w p f (x.args m N b A k) σ q
      (sampling (s.sampler A) (s.bill A) t σ +
        (Node.charge N b w ℓ δ + 300) * (Machine.units (Nat.clog 2 k) (Size G) k:ℝ≥0∞) +
        ((launchTime m (Size G)+600:ℕ):ℝ≥0∞))
      (before G a x w)
      (fun last => last ≤ frontier N (ForestRound.exponent D) (j+(N+2)^2))
      (after G a x w k Z) := by
  intro s t he
  obtain ⟨hbody,hlaunch,hdriver⟩ := parts hp
  have hw' := Node.constant h
  have hou := start x (by omega : m ≤ N) hu (le_max_left _ _) hx
  have hroom := Node.capacity h (J := (N+2)^4) le_rfl
  have hs : j+1 ≤ (N+2)^4 := by have : 1 ≤ (N+2)^2 := Nat.one_le_pow _ _ (by omega); omega
  have hfit : x.out m k < 2^w := hou.trans_lt
    ((Nat.mul_le_mul_right _ hs).trans_lt hroom)
  have henv : x.env k+4 < 2^w := by
    unfold Addr.out Addr.root Addr.mask Addr.hdr at hfit
    omega
  have hdst : x.base+1+2*k < 2^w := by unfold Addr.env at henv; omega
  let C := Node.machine m (x.env k+5) (x.env k+5+m) hdriver h hQ hA ha henv
    (le_refl ((N+2)^4))
  let L := localGraph G hm
  have hu' : k ≤ N := by omega
  have hstep := steps C hk hu' hslots
  have hb : j+1+Node.stride N b A+C.fuel (k/2)+C.fuel (k-k/2) ≤ j+(N+2)^2 := by
    change 1+Node.stride N b A+_+_ ≤ _ at hstep
    omega
  have hj' := hb.trans hj
  obtain ⟨q₀,q₁,τ,T,hread,hq,hcost,hverify⟩ :=
    C.verify_split L Fin.val hk hu' a (fun i => i.isLt) (z := Z) (σ := σ) (q := q) he
  apply Driver.call hbody
  intro st hf ω h₀ hregs hmem hσ
  obtain ⟨y,t₁,h₁,hsave,hpos,ht₁,hr,heval,hinit⟩ :=
    enter G a x ω hlaunch (by omega) hfit h₀ hregs hmem
  have hσ' : skipBits (hold y (Size G)).pos ω = σ := by change skipBits y.pos ω = σ; rwa [hpos]
  have hword := (hsave.wordsOk (h₁.wordsOk h₀).1).1
  obtain ⟨y',t₂,mid,h₂,ht₂,hpos',hr',⟨hfront,hboth⟩,hwait⟩ :=
    root G a x hm hk hu' s h (Node.driver_parts hdriver).2 hQ hA hw
      (by omega : j+1+Node.stride N b A ≤ (N+2)^4) hfit hou τ hread 11 hword heval hinit hσ'
  have hnext : skipBits y'.pos ω = skipBits q₀ σ := by rw [hpos',← offset_add,hσ']
  have hv := verify_args x hr hr' (by omega) hfit
  let I := L.result C.Q C.c hk hu' a τ
  obtain ⟨z,t₃,last,h₃,ht₃,hpos'',hr'',hl,hfinal⟩ :=
    (Call.frame (hverify (ans := x.base) hboth hdst hfront hj')
      (flat_verify (N := N) (b := b) (A := A) (k := k) (w := w) G x I.toLeft I.toRight mid)
      (input G a x * Assn.list (x.hdr m k) [N,b,A,x.sg,x.sz])) 12
        (h₂.wordsOk hword).1 hv hwait hnext
  obtain ⟨hseq,hposition⟩ := glue h₁ hsave h₂ h₃ hr'' hpos hpos' hpos'' hq
  refine ⟨z,_,last,hseq,?_,hposition,?_,close G a x Z last hfinal⟩
  · exact body_cost ht₁ ht₂ ht₃ hcost
  · exact hl.trans (Nat.mul_le_mul_right _ hb)

end GraphicMI.Ram.PackTrial
