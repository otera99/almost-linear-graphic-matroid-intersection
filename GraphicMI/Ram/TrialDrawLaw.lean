module

public import GraphicMI.Ram.TrialDrawTape
public import GraphicMI.Ram.PerturbSample
public import GraphicMI.SamplingSolver

/-!
# Exact RAM trial draws through arbitrarily many restarts

Every trial begins at the end of the previous one. Both arrays,
their cost and the new coin offset are identified in the same run.
The deterministic argument overhead is added separately to the two
loop costs of `Sampling.arrays`.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialDraw
open WordRAM RangeSampler MeasureTheory Restart Sampling
open scoped ENNReal

variable {w n R t m N b A f : ℕ} {p : Program} {α β : Type*} [Fintype α]

structure Contract (w R n m t : ℕ) (P : PrefixSampler α)
    (encode : α → List ℕ) (bill : Sampling.Cost) : Prop where
  length : ∀ x, (encode x).length = m+t
  budget : Sampling.Budget bill (m+1+(t+1))
  run : ∀ {f : ℕ} {p : Program} {st : State} {args : List Expr}
    {a q : ℕ} {ω : Bits} {τ : α} (r : ℕ), p.procs[f]? = some draw →
    1 < 2^w → Args w st args R n a m t → a+m+t < 2^w →
    P.read (skipBits st.pos ω) = some (q,τ) →
    Done p f r st args a m t q ω (encode τ) (bill (skipBits st.pos ω)) w

variable {E : Type*} [Fintype E] [DecidableEq E] (order : Fin m ≃ E)
  (hr : Nat.clog 2 (perturbRange N b) ≤ w)

theorem ordinary (A : ℕ) (hc : Nat.clog 2 (classBudget N) ≤ w) :
    Contract w (perturbRange N b) (classBudget N) m (ordinaryCount N b A)
      (ordinarySampler order hr A hc) (fun τ => values (τ.1 ∘ order) ++ classes τ.2)
      (arrays order hr hc (classBudget_pos N) (ordinaryCount N b A)) := by
  refine ⟨fun τ => ?_,arrays_budget _ _ _ _ _,?_⟩
  · rw [List.length_append,values_length,classes_length]; rfl
  · exact fun r hp hw hi ha hq => ordinary_read order hr hc r hp hw hi ha hq

theorem scaled [NeZero n] (A : ℕ) (hn : Nat.clog 2 n ≤ w) :
    Contract w (perturbRange N b) n m (rounds N b A)
      (scaledSampler order hr A hn) (fun τ => values (τ.1 ∘ order) ++ values τ.2)
      (arrays order hr hn (NeZero.pos _) (rounds N b A)) := by
  refine ⟨fun τ => ?_,arrays_budget _ _ _ _ _,?_⟩
  · rw [List.length_append,values_length,values_length]; rfl
  · exact fun r hp hw hi ha hq => scaled_read order hr hn r hp hw hi ha hq

namespace Contract

variable [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {P : PrefixSampler α} {encode : α → List ℕ} {bill : Sampling.Cost}
  (C : Contract w R n m t P encode bill)

include C

theorem estimate {attempt : α → Option β} {valid : β → Prop} {M : ℕ}
    (hg : Restart.Guarantee attempt valid M) (hm : 2 ≤ M) :
    Estimate (Attempt.fixed P attempt) valid bill (m+1+(t+1)) M :=
  fixed_estimate P hg hm C.budget

theorem stream (hp : p.procs[f]? = some draw) (hw : 1 < 2^w) (pos : ℕ) :
    ∀ᵐ ω ∂coins, ∀ (i r a : ℕ) (st : State) (args : List Expr),
      st.pos = pos + P.offset (skipBits pos ω) i →
      Args w st args R n a m t → a+m+t < 2^w →
      ∃ d z, Runs w p ω (.call r f args) st .normal z (charge args m t d) ∧
        Wrote st z r a (d*w) (m+t) (encode (P.stream (skipBits pos ω) i)) ∧
        z.pos = pos + P.offset (skipBits pos ω) (i+1) ∧
        (charge args m t d : ℝ≥0∞) =
          argsSize args + bill ((P.rest^[i]) (skipBits pos ω)) + 2 := by
  have he : ∀ᵐ σ ∂coins.map (skipBits pos), ∀ i,
      ∃ q, P.read (skipBits (P.offset σ i) σ) = some (q,P.stream σ i) ∧
        P.offset σ (i+1) = P.offset σ i + q := by
    rw [show coins.map (skipBits pos) = coins from coins_map_shift _]
    exact P.stream_offsets
  filter_upwards [ae_of_ae_map (measurable_skipBits pos).aemeasurable he] with ω hω
  intro i r a st args hs hi ha
  obtain ⟨q,hq,hoff⟩ := hω i
  have hh : skipBits st.pos ω = skipBits (P.offset (skipBits pos ω) i) (skipBits pos ω) := by
    rw [hs]; funext j; exact congrArg ω (Nat.add_assoc _ _ _)
  obtain ⟨d,z,rfl,hbill,hcall,hpost⟩ := C.run (ω := ω) r hp hw hi ha (by rw [hh]; exact hq)
  exact ⟨d,z,hcall,hpost,by rw [hpost.1,hs,hoff,Nat.add_assoc],
    by rw [hbill,hh,P.offset_eq]⟩

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem expected (args : List Expr) (pos : ℕ) :
    (∫⁻ ω, (argsSize args : ℝ≥0∞) + bill (skipBits pos ω) + 2 ∂coins) ≤
      argsSize args + (50:ℝ≥0∞)*(m+1+(t+1) : ℕ) + 2 := by
  rw [lintegral_add_right _ measurable_const,lintegral_add_left measurable_const,
    ←lintegral_map C.budget.measurable (measurable_skipBits pos),
    show coins.map (skipBits pos) = coins from coins_map_shift _,
    lintegral_const,lintegral_const,measure_univ,mul_one,mul_one]
  exact add_le_add_left (add_le_add_right C.budget.expected _) _

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem tail (args : List Expr) (pos j : ℕ) :
    coins {ω | (argsSize args : ℝ≥0∞) + (12*(j:ℝ≥0∞)+26)*(m+1+(t+1) : ℕ) + 2 <
      argsSize args + bill (skipBits pos ω) + 2} ≤
      ((m+1+(t+1) : ℕ):ℝ≥0∞) * 2⁻¹ ^ j := by
  refine le_trans ?_ ((coins_shift_preimage_le pos _).trans (C.budget.tail j))
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_not_ge fun h => hω.not_ge (add_le_add_left (add_le_add_right h _) _)

end Contract

local instance (N b : ℕ) : NeZero (perturbRange N b) :=
  ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

local instance (N : ℕ) : NeZero (classBudget N) := ⟨(classBudget_pos _).ne'⟩

theorem ordinary_all (hc : Nat.clog 2 (classBudget N) ≤ w)
    {st : State} {args : List Expr} {a : ℕ} (r : ℕ)
    (hp : p.procs[f]? = some draw) (hw : 1 < 2^w)
    (hi : Args w st args (perturbRange N b) (classBudget N) a m (ordinaryCount N b A))
    (ha : a+m+ordinaryCount N b A < 2^w) (ω : Bits) :
    let t := ordinaryCount N b A
    let τ := (ordinarySampler order hr A hc).value (skipBits st.pos ω)
    ∃ z, Runs w p ω (.call r f args) st .normal z (argsSize args + 34*(m+t)+10) ∧
      Wrote st z r a ((m+t)*w) (m+t) (values (τ.1 ∘ order) ++ classes τ.2) := by
  let t := ordinaryCount N b A
  let P := ordinarySampler order hr A hc
  let σ := skipBits st.pos ω
  let e := roundOrder (trialRounds N b A-1+1)
  have h₁ := (Perturb.Sampled.indexed_read order hr σ perturb_modulus).1
  have h₂ := (Perturb.Sampled.indexed_read e hc (skipBits (m*w) σ) class_modulus).1
  have hs : P.read σ = some (m*w+t*w,
      (Perturb.Sampled.sample order hr σ,Perturb.Sampled.sample e hc (skipBits (m*w) σ))) :=
    ((indexed order hr).sequence_iff (indexed e hc)).mpr ⟨_,_,h₁,h₂,rfl⟩
  rw [←Nat.add_mul] at hs
  obtain ⟨d,z,hd,_,hcall,hpost⟩ := ordinary_read order hr hc r hp hw hi ha hs
  have hw' : 0 < w := Nat.pos_of_ne_zero (by intro e; simp [e] at hw)
  have he : P.value σ = _ := congrArg Prod.snd (P.packet_read hs)
  have hz : d = m+t := (Nat.eq_of_mul_eq_mul_right hw' hd).symm
  dsimp only
  rw [show (ordinarySampler order hr A hc).value (skipBits st.pos ω) = _ from he]
  exact ⟨z,by rw [show argsSize args + 34*(m+t)+10 = charge args m t d by unfold charge; omega]
              exact hcall,hpost⟩

end GraphicMI.Ram.TrialDraw
