module

public import GraphicMI.Ram.CodecTime
public import GraphicMI.RoundSolver
public import WordRAM.Entry

/-! Transfer the solver specification to a call inside the host program. -/

@[expose] public section
namespace GraphicMI.Ram

open WordRAM Filter Topology MinCostFlow

theorem positive_constant {I : Instance} {c t : ℕ} {Q : Program}
    {out : List ℕ} {ω : ℕ → Bool}
    (h : RunsTo (wordSize c I.encode) Q I.encode ω out t) : 1 ≤ c := by
  by_contra! hc
  obtain ⟨o,st,h',_⟩ := runsTo_iff_exists_runs.mp h
  obtain ⟨_,_,_,_,_,ha,_⟩ := runs_call_iff.mp h'
  simp [evalArgs,Expr.eval,wordSize,show c = 0 by omega,Instance.encode] at ha

def Controlled (I : Instance) (N D : ℕ) : Prop :=
  let M := (N+2)^(D+1)
  I.n ≤ M ∧ I.m ≤ M ∧ I.maxCapacity ≤ M ∧ I.maxCost ≤ M

theorem controlled_of_run {I : Instance} {c t d N : ℕ} {Q : Program}
    {out : List ℕ} {ω : ℕ → Bool}
    (h : RunsTo (wordSize c I.encode) Q I.encode ω out t)
    (hn : I.n ≤ (N+2)^d) (hm : I.m ≤ (N+2)^d)
    (hu : I.maxCapacity ≤ (N+2)^d) (hc : I.maxCost ≤ (N+2)^d) :
    Controlled I N (c * (2*d+16)) := by
  have hd := Nat.le_mul_of_pos_left (2*d+16) (positive_constant h)
  have hpow := Nat.pow_le_pow_right (show 0 < N+2 by omega)
    (show d ≤ c * (2*d+16) + 1 by omega)
  exact ⟨hn.trans hpow,hm.trans hpow,hu.trans hpow,hc.trans hpow⟩

/-- One call at an arbitrary location in the host program. The interface
charges argument evaluation, relocation, input copying, and the solver.
The new frontier index increases by one. -/
def Hosted (Q : Program) (c D N : ℕ) (args : List Expr) (I : Instance)
    (out : List ℕ) (time : ℕ) : Prop :=
  Available I N ∧ Controlled I N D ∧ (∃ t, (∀ ω, RunsTo (wordSize c I.encode) Q I.encode ω out t) ∧
    wordSize c I.encode ≤ D * bits N ∧ chargeTime Q c t I args N ≤ time) ∧
    ∀ (p : Program) (slot r a h j R d : ℕ) (input : List ℕ)
    (st : State) (ω : ℕ → Bool),
    let w := wordSize (R + d + 1) input
    D ≤ d → p.HasAt slot (runner Q c slot) →
    N ≤ input.length + input.foldr max 0 →
    j + 2 ≤ (N+2)^R → h ≤ frontier N d j →
    evalArgs w st args = some [a, I.encode.length, h] →
    a + I.encode.length ≤ h → ListAt st.mem a I.encode → ZeroFrom st.mem h →
    ∃ st' t', Runs w p ω (.call r slot args) st .normal st' t' ∧ t' + reserve I N ≤ time ∧
      st'.regs = Function.update st.regs r (h + 1 + 2^wordSize c I.encode) ∧
      st'.mem h = out.length ∧ ListAt st'.mem (h+1) out ∧
      (∀ i < h, st'.mem i = st.mem i) ∧ ZeroFrom st'.mem (h + 1 + 2^wordSize c I.encode) ∧
      h + 1 + 2^wordSize c I.encode ≤ frontier N d (j+1)

theorem hosted_of_run {Q : Program} {c D N t : ℕ} {I : Instance} {out : List ℕ}
    (args : List Expr) (hc : Available I N) (hi : Controlled I N D)
    (hw : wordSize c I.encode ≤ D * bits N)
    (hr : ∀ ω, RunsTo (wordSize c I.encode) Q I.encode ω out t) :
    Hosted Q c D N args I out (chargeTime Q c t I args N) := by
  refine ⟨hc,hi,⟨t,hr,hw,le_rfl⟩,?_⟩
  intro p slot r a h j R d input st ω w hd hp hi hj hh ha hfree hs hz
  have hw' := hw.trans (Nat.mul_le_mul_right _ hd)
  obtain ⟨st',t',run,regs,len,payload,frame,clear,cost⟩ :=
    embedded_call (r := r) (ω := ω) hp ha hfree hs hz (room hi hj hh hw') hr
  exact ⟨st',t',run,Nat.add_le_add_right cost _,regs,len,payload,frame,clear,advance hh hw'⟩

/-- Every valid call satisfying the global size promises admits this
hosted bound. The number of vertices and arcs here are local to the
current network and the constants are uniform over all calls. -/
theorem hosted_eventually (Q : Program) (c : ℕ) (K : ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (args : List Expr) (B : ℝ) (d : ℕ) :
    ∃ D : ℕ, ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ I : Instance, I.IsValid → Fits N B d I →
      ∀ out : List ℕ, (∃ t : ℕ, (t : ℝ) ≤ timeBound K ε I ∧
        ∀ ω, RunsTo (wordSize c I.encode) Q I.encode ω out t) →
      ∃ t : ℕ, Hosted Q c D N args I out t ∧
        Real.log ((N : ℝ) + 2) ^ k * t ≤ (localSize I : ℝ) * ((N : ℝ) + 2) ^ δ := by
  refine ⟨c * (2 * (d + 2) + 16), ?_⟩
  intro k δ hδ
  filter_upwards [parameters_of_fits B d,charge_time Q args c K ε hε B d k hδ,
    available_eventually B d] with N hp ht hav
  rintro I hv hf out ⟨t,hc,hr⟩
  obtain ⟨hn,hm,hu,hcost⟩ := hp I hf
  have hw := word_bound c N (d+2) I.encode (encoding_bound I hv _ hn hm hu hcost)
  exact ⟨_,hosted_of_run args (hav I hv hf)
    (controlled_of_run (hr (fun _ => false)) hn hm hu hcost) hw hr,ht I hv hf t hc⟩

end GraphicMI.Ram
