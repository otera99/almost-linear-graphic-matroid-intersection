module

public import GraphicMI.Ram.TrialParamsMain
public import GraphicMI.Ram.SampleTableLaw

/-!
# Callable exact uniform sampler on an arbitrary suffix of the coin stream

The four procedure arguments are the range n, the least power of two at
least n, the start address and the exclusive end address. The sampler
returns 0 after writing the exact range samples. An unbounded rejection
loop has no finite deterministic cost on every tape, so the deterministic
statement is for each terminating prefix. The probabilistic consequences
bound the rejected words as well as the successful ones.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialDraw
open WordRAM WordRAM.Sep RangeSampler MeasureTheory
open scoped ENNReal

def regs : SampleRegs := ⟨0,1,4,2,3,by decide,by intro i hi; omega⟩

def fill : Stmt := regs.fill

def modulus (n : ℕ) := 2^Nat.clog 2 n

wram_def envelope (lg : ℕ) (n) {
  b := lg(n)
  return 1 <<< b
}

def envelopeSpec (n : ℕ) : Spec Unit where
  pre _ args := ⌜args = [n]⌝
  post _ args z := ⌜args = [n] ∧ z=modulus n⌝

variable {w n f r t a q b d N k l A : ℕ} {st z : State} {ω : Bits}
  {p : Program} {args : List Expr} {x : Fin t → Fin n}

theorem envelope_meets {lg : ℕ} (hp : p.procs[f]? = some (envelope lg))
    (hg : Meets w p lg ((TrialParams.logSpec w).withCost fun _ _ => 12*w+19))
    (hn : modulus n < 2^w) (hw : 1 < 2^w) :
    Meets w p f ((envelopeSpec n).withCost fun _ _ => 12*w+30) := by
  have hn' : n < 2^w := (Nat.le_pow_clog (by decide) _).trans_lt hn
  have he : 1 <<< Nat.clog 2 n = modulus n := TrialParams.shift _
  sep_enter
  sep_run

theorem class_modulus : modulus (classBudget N) = classBudget N := by
  simp only [modulus,classBudget,Nat.clog_pow 2 _ (by decide)]

theorem perturb_modulus : modulus (perturbRange N b) = perturbRange N b := by
  simp only [modulus,perturbRange,Nat.clog_pow 2 _ (by decide)]

theorem scaled_modulus (hN : 2 ≤ N) (hk : 0 < k) (hl : 0 < l) (hk' : k ≤ N)
    (hl' : l ≤ N) (hw : TrialParams.width N b d ≤ w) :
    modulus (scaledAlphabet k l N) < 2^w := by
  have hn : N < 2^(Nat.log 2 N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hK : classBudget N ≤ 2^(5*(Nat.log 2 N+1)) := by
    rw [Nat.mul_comm,pow_mul,show 5 = 4+1 by decide,pow_succ]
    have h₁ : 12 ≤ (2^(Nat.log 2 N+1))^4 :=
      (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left (hN.trans hn.le) _)
    exact (classBudget_upper _).trans (Nat.mul_le_mul h₁ Nat.lt_two_pow_self.le)
  have hdim (x : ℕ) (hx : x ≤ N) : 2*x*classBudget N ≤ 2^(7*(Nat.log 2 N+1)) := by
    rw [show 7 = (1+1)+5 by decide, Nat.add_mul, Nat.add_mul, one_mul, pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hN.trans hn.le) (hx.trans hn.le)) hK
  have hv := Nat.mul_le_mul (hdim k hk') (hdim l hl')
  rw [←pow_add] at hv
  have hs := (scaled_sample_size (scaledAlphabet_pos hk hl N)).2
  refine hs.trans_le ((Nat.mul_le_mul_left 2 hv).trans ?_)
  rw [←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  unfold TrialParams.width at hw
  nlinarith

theorem range_fits (hn : modulus n < 2^w) : Nat.clog 2 n ≤ w :=
  Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hn)

def values (x : Fin t → Fin n) : List ℕ := List.ofFn fun i => (x i).val

@[simp] theorem values_length (x : Fin t → Fin n) : (values x).length = t := List.length_ofFn

def Wrote (st z : State) (r a q t : ℕ) (xs : List ℕ) :=
  z.pos = st.pos+q ∧ z.regs = Function.update st.regs r 0 ∧ ListAt z.mem a xs ∧
    ∀ j, j < a ∨ a+t ≤ j → z.mem j = st.mem j

def Post (st z : State) (r a q : ℕ) (x : Fin t → Fin n) :=
  Wrote st z r a q t (values x)

def Inputs (w : ℕ) (st : State) (args : List Expr) (n a t : ℕ) :=
  evalArgs w st args = some [n,modulus n,a,a+t]

def cost (args : List Expr) (t d : ℕ) := argsSize args + (12*d+22*t+4) + 1

variable [NeZero n] (h : Nat.clog 2 n ≤ w)

/-- The caller may have consumed any number of bits, including the output
of a previous call of random duration. -/
theorem call_read (r : ℕ) (hp : p.procs[f]? = some fill) (hw : 1 < 2^w)
    (hi : Inputs w st args n a t) (ha : a+t < 2^w)
    (hq : ((exactRange w n h).many t).read (skipBits st.pos ω) = some (q,x)) :
    ∃ d z, q = d*w ∧ SampleRegs.words h t (skipBits st.pos ω) = (d : ℝ≥0∞) ∧
      Runs w p ω (.call r f args) st .normal z (cost args t d) ∧ Post st z r a q x := by
  let u := startState [n,modulus n,a,a+t] st.mem st.pos
  have hs : regs.Inputs u n a t := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨d,y,he,hd,hr,hp₁,_,_,hv,hf⟩ := regs.fill_read h p hw hs ha hq
  let z := {y with regs := Function.update st.regs r 0}
  refine ⟨d,z,he,hd,runs_call_iff.mpr ⟨_,_,_,_,_,hi,hp,hr,rfl,rfl,rfl⟩,hp₁,rfl,?_,hf⟩
  intro i hi
  rw [values_length] at hi
  simpa [values,z] using hv ⟨i,hi⟩

theorem Wrote.frame {xs : List ℕ} (hz : Wrote st z r a q t xs) (hlen : xs.length = t) (ha : a+t < 2^w) {h hf : Heap} {c : ℤ}
    (ho : Assn.free a t h c) (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) :
    ∃ h', Assn.list a xs h' c ∧ h'.Disjoint hf ∧ (h'.union hf).In z.mem ∧ h'.AddrOk w := by
  have outside (i : ℕ) (hmem : hf i ≠ none) : i < a ∨ a+t ≤ i := by
    by_contra! hbad
    have hi : i-a < (List.replicate t (0:ℕ)).length := by simp; omega
    obtain ⟨h₁,h₂,c₁,c₂,h₁₂,he,_,⟨hh,_⟩,_⟩ := Assn.list_le_pointsTo hi h c ho
    have hi' : a+(i-a) = i := by omega
    have hne : h i ≠ none := by rw [he,hh,hi',Heap.union_apply,Heap.single_apply_self]; simp
    exact hmem ((hd i).resolve_left hne)
  obtain ⟨h',hl,hz',hok⟩ := Assn.exists_list_of_listAt (w := w) hz.2.2.1
    (by rw [hlen]; omega)
  have hd' : h'.Disjoint hf := by
    intro i
    by_cases hm : hf i = none
    · exact .inr hm
    left
    by_contra hne
    have := Assn.list_dom hl hne
    rw [hlen] at this
    have := outside i hm
    omega
  have hrest : hf.In z.mem := by
    intro i v hi
    exact (hz.2.2.2 i (outside i (by simp [hi]))).trans (((Heap.in_union hd).mp hin).2 i v hi)
  rw [Assn.list_credits ho]
  exact ⟨h',hl,hd',(Heap.in_union hd').mpr ⟨hz',hrest⟩,hok⟩

omit [NeZero n] in
theorem Post.frame (hz : Post st z r a q x) (ha : a+t < 2^w) {h hf : Heap} {c : ℤ}
    (ho : Assn.free a t h c) (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) :
    ∃ h', Assn.list a (values x) h' c ∧ h'.Disjoint hf ∧ (h'.union hf).In z.mem ∧ h'.AddrOk w :=
  Wrote.frame hz (values_length x) ha ho hd hin

noncomputable def steps (args : List Expr) (t pos : ℕ) (ω : Bits) :=
  (argsSize args : ℝ≥0∞) + SampleRegs.steps h t pos ω + 1

theorem call_ae (r : ℕ) (hp : p.procs[f]? = some fill) (hw : 1 < 2^w)
    (hi : Inputs w st args n a t) (ha : a+t < 2^w) :
    ∀ᵐ ω ∂coins, ∃ d z, Runs w p ω (.call r f args) st .normal z (cost args t d) ∧
      Post st z r a (d*w) (SampleRegs.values h t st.pos ω) ∧
      skipBits z.pos ω = SampleRegs.remaining h t st.pos ω ∧
      steps h args t st.pos ω = (cost args t d : ℝ≥0∞) := by
  let P := (exactRange w n h).many t
  have he : ∀ᵐ σ ∂coins.map (skipBits st.pos), ∃ q x, P.read σ = some (q,x) := by
    rw [show coins.map (skipBits st.pos) = coins from coins_map_shift _]
    exact P.done
  filter_upwards [ae_of_ae_map (measurable_skipBits st.pos).aemeasurable he] with ω hω
  obtain ⟨q,x,hq⟩ := hω
  obtain ⟨d,z,rfl,hd,hr,hpost⟩ := call_read h r hp hw hi ha hq
  have ht := P.packet_read hq
  refine ⟨d,z,hr,?_,?_,?_⟩
  · change Post st z r a (d*w) (P.packet (skipBits st.pos ω)).2
    rw [ht]
    exact hpost
  · change skipBits z.pos ω = skipBits (P.packet (skipBits st.pos ω)).1 (skipBits st.pos ω)
    rw [ht,hpost.1]
    funext j
    simp [skipBits,Nat.add_assoc]
  · simp [steps,cost,SampleRegs.steps,hd]

theorem expected (args : List Expr) (t pos : ℕ) :
    (∫⁻ ω, steps h args t pos ω ∂coins) ≤
      (argsSize args : ℝ≥0∞) + (46*(t:ℝ≥0∞)+4) + 1 := by
  unfold steps
  rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
    lintegral_const, lintegral_const,measure_univ,mul_one,mul_one]
  exact add_le_add_left (add_le_add_right (SampleRegs.fill_expected h t pos) _) _

theorem tail (args : List Expr) (t pos j : ℕ) :
    coins {ω | (cost args t (t*j) : ℝ≥0∞) < steps h args t pos ω} ≤
      (t:ℝ≥0∞)*2⁻¹^j := by
  apply le_trans _ (SampleRegs.fill_tail h t pos j)
  apply measure_mono
  intro ω hω
  contrapose hω
  simp only [Set.mem_ofPred_eq,not_lt,cost,steps,Nat.cast_add,Nat.cast_one] at *
  exact add_le_add_left (add_le_add_right hω _) _

end GraphicMI.Ram.TrialDraw
