module

public import GraphicMI.Ram.TrialDrawBatch
public import GraphicMI.SamplingTable

/-!
# A physical trial tape, with semantic sampling cost

Ordinary tapes use one class for each side: the two cells at offsets
2i and 2i+1 correspond to false and true. Scaled tapes use one joint
index per round. The two loops cost exactly `Sampling.arrays` on the
corresponding suffix, plus the call arguments and two control steps.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialDraw
open WordRAM RangeSampler MeasureTheory Restart
open scoped ENNReal

variable {w n t m N b A r a f q : ℕ} {ω : Bits} {st : State} {args : List Expr}
  {p : Program}

def roundOrder (t : ℕ) : Fin (t*2) ≃ (Fin t × Bool) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

theorem order_address (i : Fin t) (s : Bool) :
    ((roundOrder t).symm (i,s)).val = 2*i.val+s.toNat := by
  change (finTwoEquiv.symm s).val + 2*i.val = _
  cases s <;> rw [Nat.add_comm] <;> rfl

def classes (τ : Fin t × Bool → Fin n) := values (τ ∘ roundOrder t)

@[simp] theorem classes_length (τ : Fin t × Bool → Fin n) : (classes τ).length = t*2 :=
  values_length _

theorem class_cell (τ : Fin t × Bool → Fin n) (i : Fin t) (s : Bool) :
    (classes τ)[2*i.val+s.toNat]'(by rw [classes_length, ←order_address]; exact Fin.isLt _) =
      (τ (i,s)).val := by
  have he : (⟨2*i.val+s.toNat, by rw [←order_address]; exact Fin.isLt _⟩ : Fin (t*2)) =
      (roundOrder t).symm (i,s) := Fin.ext (order_address i s).symm
  simp only [classes,values,List.getElem_ofFn,Function.comp_apply,he,Equiv.apply_symm_apply]

theorem scaled_cell {k l : ℕ} (τ : Fin t → Fin (scaledAlphabet k l N)) (i : Fin t) :
    let x := (values τ)[i.val]'(by rw [values_length]; exact i.isLt)
    let z : Fin (2*k*classBudget N) × Fin (2*l*classBudget N) := finProdFinEquiv.symm (τ i)
    x / (2*l*classBudget N) = z.1.val ∧ x % (2*l*classBudget N) = z.2.val := by
  simp only [values,List.getElem_ofFn]
  exact ⟨rfl,rfl⟩

local instance (N b : ℕ) : NeZero (perturbRange N b) :=
  ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

local instance (N : ℕ) : NeZero (classBudget N) := ⟨(classBudget_pos _).ne'⟩

variable {E : Type*} [Fintype E] [DecidableEq E] (order : Fin m ≃ E)
  (hr : Nat.clog 2 (perturbRange N b) ≤ w)

noncomputable def ordinarySampler (A : ℕ) (hc : Nat.clog 2 (classBudget N) ≤ w) :
    PrefixSampler (AlgorithmTape E N b A) :=
  (indexed order hr).pair (indexed (roundOrder _) hc)

theorem ordinary_law (A : ℕ) (hc : Nat.clog 2 (classBudget N) ≤ w) :
    coins.map (ordinarySampler order hr A hc).stream = iid (uniform (AlgorithmTape E N b A)) :=
  (ordinarySampler order hr A hc).stream_law

theorem indexed_many (h : Nat.clog 2 n ≤ w) {x : E → Fin n}
    (hq : (indexed order h).read ω = some (q,x)) :
    ((exactRange w n h).many m).read ω = some (q,x ∘ order) := by
  obtain ⟨⟨k,y⟩,hy,he⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simpa [Function.comp_def] using hy

def Done (p : Program) (f r : ℕ) (st : State) (args : List Expr) (a m t q : ℕ)
    (ω : Bits) (xs : List ℕ) (bill : ℝ≥0∞) (w : ℕ) :=
  ∃ d z, q=d*w ∧ (charge args m t d : ℝ≥0∞) = argsSize args + bill + 2 ∧
    Runs w p ω (.call r f args) st .normal z (charge args m t d) ∧
    Wrote st z r a q (m+t) xs

theorem draw_pair {β : Type*} [Fintype β] [NeZero n] (hn : Nat.clog 2 n ≤ w)
    (Q : PrefixSampler β) (pack : β → Fin t → Fin n)
    (hpack : ∀ {σ q y}, Q.read σ = some (q,y) →
      ((exactRange w n hn).many t).read σ = some (q,pack y))
    (r : ℕ) (hp : p.procs[f]? = some draw) (hw : 1 < 2^w)
    (hi : Args w st args (perturbRange N b) n a m t) (ha : a+m+t < 2^w)
    {τ : (E → Fin (perturbRange N b)) × β}
    (hq : ((indexed order hr).pair Q).read (skipBits st.pos ω) = some (q,τ)) :
    Done p f r st args a m t q ω (values (τ.1 ∘ order) ++ values (pack τ.2))
      (Sampling.arrays order hr hn (NeZero.pos _) t (skipBits st.pos ω)) w := by
  obtain ⟨x,y⟩ := τ
  obtain ⟨q₁,q₂,h₁,h₂,rfl⟩ := ((indexed order hr).sequence_iff Q).mp hq
  obtain ⟨d,z,hd,he,hcall,hz⟩ := draw_read hr hn r hp hw hi ha perturb_modulus
    (indexed_many order hr h₁) (hpack h₂)
  refine ⟨d,z,hd,?_,hcall,hz⟩
  rw [draw_steps hr hn args st.pos he]
  have e : skipBits 0 (skipBits st.pos ω) = skipBits st.pos ω := by funext i; simp [skipBits]
  simp only [Sampling.arrays,PrefixSampler.rest,(indexed order hr).packet_read h₁,
    SampleRegs.steps,e]

def ordinaryCount (N b A : ℕ) := (trialRounds N b A - 1 + 1)*2

theorem ordinary_read (hc : Nat.clog 2 (classBudget N) ≤ w)
    (r : ℕ) (hp : p.procs[f]? = some draw) (hw : 1 < 2^w)
    (hi : Args w st args (perturbRange N b) (classBudget N) a m (ordinaryCount N b A))
    (ha : a+m+ordinaryCount N b A < 2^w) {τ : AlgorithmTape E N b A}
    (hq : (ordinarySampler order hr A hc).read (skipBits st.pos ω) = some (q,τ)) :
    Done p f r st args a m (ordinaryCount N b A) q ω (values (τ.1 ∘ order) ++ classes τ.2)
      (Sampling.arrays order hr hc (classBudget_pos N) (ordinaryCount N b A) (skipBits st.pos ω)) w :=
  draw_pair order hr hc (indexed (roundOrder _) hc) (fun y => y ∘ roundOrder _)
    (fun h => indexed_many _ _ h) r hp hw hi ha hq

theorem scaled_read [NeZero n] (hn : Nat.clog 2 n ≤ w)
    (r : ℕ) (hp : p.procs[f]? = some draw) (hw : 1 < 2^w)
    (hi : Args w st args (perturbRange N b) n a m (Sampling.rounds N b A))
    (ha : a+m+Sampling.rounds N b A < 2^w) {τ : ScaledInput E n N b A}
    (hq : (scaledSampler order hr A hn).read (skipBits st.pos ω) = some (q,τ)) :
    Done p f r st args a m (Sampling.rounds N b A) q ω (values (τ.1 ∘ order) ++ values τ.2)
      (Sampling.arrays order hr hn (NeZero.pos _) (Sampling.rounds N b A) (skipBits st.pos ω)) w :=
  draw_pair order hr hn ((exactRange w n hn).many _) id (fun h => h) r hp hw hi ha hq

theorem counts (hN : 0 < N) (b A : ℕ) :
    ordinaryCount N b A = trialRounds N b A * 2 ∧ Sampling.rounds N b A = scaledRounds N b A := by
  have hs : 0 < scaledRounds N b A := roundBudget_pos hN (Nat.mul_pos (by decide)
    (classBudget_pos _)) (profitBudget_pos _ _ _) _
  simp only [ordinaryCount,Sampling.rounds,Nat.sub_add_cancel (trialRounds_pos hN b A),
    Nat.sub_add_cancel hs,and_self]

end GraphicMI.Ram.TrialDraw
