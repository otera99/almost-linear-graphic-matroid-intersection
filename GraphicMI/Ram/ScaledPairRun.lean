module

public import GraphicMI.Ram.ScaledPairFrame
public import GraphicMI.Ram.FreshSetup

/-! Sampling and execution of a scaled pair at an arbitrary tape offset.
The actual charge includes all rejections and the two initialized children. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Pair
open WordRAM WordRAM.Sep CentroidRoots TrialSetup Fresh FlowDriver
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2300000

variable {p Q : Program} {n r m M N c D k l b d j A f w J : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
    (X : Source G N) (Y : Source H N)
    (v : Ptr) (u : Addr) (a : Fin M → ℤ) (id : Fin m → Fin M) (flip : Bool)

def draw (m N b A k l : ℕ) :=
  v.args m N (perturbRange N b) flip (scaledAlphabet k l N) m (Sampling.rounds N b A)

noncomputable def arguments (b A k l : ℕ) :=
  draw v flip m N b A k l ++ args (G := G) (H := H) (N := N) v u k l (scaledRounds N b A-1)

noncomputable def pre (b A w : ℕ) :=
  Assn.free v.base (m+Sampling.rounds N b A) *
    pairInput a id (selected G m) (selected H m) v * fixed X Y u w

theorem arguments_eval {st z : State}
    (hz : z.regs = Function.update
      (startState (arguments (G := G) (H := H) (N := N) v u flip b A k l) st.mem st.pos).regs 50 0) :
    evalArgs w z solveArgs = some (args (G := G) (H := H) (N := N) v u k l (scaledRounds N b A-1)) := by
  cases z
  simp only at hz
  subst_vars
  rfl

theorem sampled (s : Settings N b d w) (h : ForestRound.Ready Q c D N b d j w δ)
    (hp : p.HasAt f (code Q c f)) (hQ : Q.IsDeterministic)
    (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)
    (hJ : J ≤ (N+2)^4)
    (hv : v.Valid m w) (hslots : v.base+m+Sampling.rounds N b A < 2^w)
    (hs : u.start ≤ frontier N (ForestRound.exponent D) J) (ho : u.out+Child.bothSpace m < 2^w)
    (τ : ScaledInput (Fin m) (scaledAlphabet k l N) N b A) :
    let q : Query N := ⟨.pair m,k,l,hk,hl,uk,ul⟩
    let I := ScaledPlan.run (X.pairPlan Y (prog Q c) (scale D+4) hk hl) (scores a id flip) b A τ
    ∃ t : ℕ, Run w p f (endBound N b A (ForestRound.exponent D) J)
      (arguments (G := G) (H := H) (N := N) v u flip b A k l) (pre X Y v u a id b A w)
      (output (G := G) (H := H) v u a id I w)
      (s.sampler A q) (s.bill A q) τ (pairTime m+t+100) ∧
      Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ := by
  intro q I
  obtain ⟨hcall,_,hsetup,hbody⟩ := parts hp
  have hwork := s.pair_works hsetup a id flip (selected G m) (selected H m) v
    (fun i => (ha i).trans hA) hv hk hl uk ul A
  have hab : ∀ i, (scores a id flip i).natAbs ≤ A := by
    intro i
    cases flip <;> simpa [scores,Perturb.score] using ha (id i)
  obtain ⟨t,ht,hbound⟩ := ForestRound.children_pair X Y
    (Padded.placed (f+9) (ForestRound.code Q c (f+9))) h.low h.high h.allow h.slack
    hA (scores a id flip) hab hk hl uk ul (h.limits X Y hJ hA) τ
    (v.first m) (fun i => (id i).val)
  refine ⟨t,?_,hbound⟩
  have hflat : Flat (pairInput a id (selected G m) (selected H m) v) := by
    unfold pairInput TrialSetup.input
    repeat' first | apply Flat.mul | apply Flat.list
  intro st args hf q₀ ω reg
  refine ScaledTrial.run (τ := τ) (upper := endBound N b A (ForestRound.exponent D) J)
    (P := pairInput a id (selected G m) (selected H m) v)
    (post := output (G := G) (H := H) v u a id I w)
    (active := active X Y v u a id flip τ.1 (TrialDraw.values τ.2) w)
    (R := retained (G := G) (H := H) v a τ.1)
    (fixed := fixed X Y u w)
    hcall hbody (ForestRound.code_no_rand hQ c _) ht hslots hflat hwork
    (fun {st _} => arguments_eval (G := G) (H := H) (N := N) (st := st) (b := b) (A := A)
      (k := k) (l := l) v u flip) ?_ reg
  exact link X Y v u a id flip τ.1 _ I _ _ _ rfl rfl hs ho

end GraphicMI.Ram.ScaledTrial.Pair
