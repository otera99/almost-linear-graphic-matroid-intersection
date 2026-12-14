module

public import GraphicMI.Ram.ScaledSplitFrame
public import GraphicMI.Ram.FreshSetup

/-! Sampling and execution of a scaled split at an arbitrary tape offset.
The actual charge includes all rejections and the two initialized children. -/

@[expose] public section
namespace GraphicMI.Ram.ScaledTrial.Split
open WordRAM WordRAM.Sep CentroidRoots TrialSetup Fresh FlowDriver
open scoped ENNReal

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2300000

variable {p Q : Program} {n m M N c D k l b d j A f w J : ℕ} {δ : ℝ}
    {G : LGraph (Fin n) (Fin m)}
    (X : Source G N)
    (v : Ptr) (u : Addr) (a : Fin M → ℤ) (id : Fin m → Fin M) (flip : Bool)

def draw (m N b A k l : ℕ) :=
  v.args m N (perturbRange N b) flip (scaledAlphabet k l N) (m+m) (Sampling.rounds N b A)

noncomputable def arguments (b A k l : ℕ) :=
  draw v flip m N b A k l ++ args (G := G) (N := N) v u k l (scaledRounds N b A-1)

noncomputable def pre (b A w : ℕ) :=
  Assn.free v.base ((m+m)+Sampling.rounds N b A) *
    splitInput a id (selected G m) v * fixed X u w

theorem arguments_eval {st z : State}
    (hz : z.regs = Function.update
      (startState (arguments (G := G) (N := N) v u flip b A k l) st.mem st.pos).regs 50 0) :
    evalArgs w z solveArgs = some (args (G := G) (N := N) v u k l (scaledRounds N b A-1)) := by
  cases z
  simp only at hz
  subst_vars
  rfl

theorem sampled (s : Settings N b d w) (h : ForestRound.Ready Q c D N b d j w δ)
    (hp : p.HasAt f (code Q c f)) (hQ : Q.IsDeterministic)
    (hA : A ≤ N^d) (ha : ∀ i, (a i).natAbs ≤ A)
    (hk : 0 < k) (hl : 0 < l) (uk : k ≤ N) (ul : l ≤ N)
    (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N) (hJ : J ≤ (N+2)^4)
    (hv : v.Valid m w) (hslots : v.base+(m+m)+Sampling.rounds N b A < 2^w)
    (hs : u.start ≤ frontier N (ForestRound.exponent D) J) (ho : u.out+Child.bothSpace m < 2^w)
    (τ : ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet k l N) N b A) :
    let q : Query N := ⟨.split m,k,l,hk,hl,uk,ul⟩
    let I := X.splitRun (prog Q c) (scale D+4) hk hl hn (scores a id flip) b A τ
    ∃ t : ℕ, Run w p (f+1) (endBound N b A (ForestRound.exponent D) J)
      (arguments (G := G) (N := N) v u flip b A k l) (pre X v u a id b A w)
      (output (G := G) v u a id I.toLeft I.toRight w)
      (s.sampler A q) (s.bill A q) τ (splitTime m+t+100) ∧
      Real.log ((N : ℝ)+2)^j * (t : ℝ) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ := by
  intro q I
  obtain ⟨_,hcall,hsetup,hbody⟩ := parts hp
  have hwork := s.split_works hsetup a id flip (selected G m) v
    (fun i => (ha i).trans hA) hv hk hl uk ul A
  have hab : ∀ i, (scores a id flip i).natAbs ≤ A := by
    intro i
    cases flip <;> simpa [scores,Perturb.score] using ha (id i)
  obtain ⟨t,ht,hbound⟩ := ForestRound.children_split X
    (Padded.placed (f+9) (ForestRound.code Q c (f+9))) h.low h.high h.allow h.slack
    hA (scores a id flip) hab hk hl uk ul hn (h.limits X X hJ hA) τ
    (v.first m) (v.second m) (fun i => (id i).val)
  refine ⟨t,?_,hbound⟩
  have hflat : Flat (splitInput a id (selected G m) v) := by
    unfold splitInput TrialSetup.input
    repeat' first | apply Flat.mul | apply Flat.list
  intro st args hf q₀ ω reg
  refine ScaledTrial.run (τ := τ) (upper := endBound N b A (ForestRound.exponent D) J)
    (P := splitInput a id (selected G m) v)
    (post := output (G := G) v u a id I.toLeft I.toRight w)
    (active := active X v u a id flip τ.1 (TrialDraw.values τ.2) w)
    (R := retained (G := G) v a τ.1)
    (fixed := fixed X u w)
    hcall hbody (ForestRound.code_no_rand hQ c _) ht hslots hflat hwork
    (fun {st _} => arguments_eval (G := G) (N := N) (st := st) (b := b) (A := A)
      (k := k) (l := l) v u flip) ?_ reg
  exact link X v u a id flip τ.1 _ I.toLeft I.toRight _ _ _ rfl rfl hs ho

end GraphicMI.Ram.ScaledTrial.Split
