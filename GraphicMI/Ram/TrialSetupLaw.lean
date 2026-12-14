module

public import GraphicMI.Ram.TrialSetupLayout

/-!
# Repeated trial preparation from a sequential stream

Sampling and the rest of setup share a single step bound. Only the
sampling terms are random. Every returned position is exactly the
starting position of the next read.
-/

@[expose] public section
namespace GraphicMI.Ram.TrialSetup
open WordRAM WordRAM.Sep TrialDraw MeasureTheory RangeSampler
open scoped ENNReal

variable {w n m N R h t f r q T : ℕ} {v : Ptr} {flip : Bool} {α : Type*}
  [Fintype α] {L : PrefixSampler α} {encode : α → List ℕ} {bill : Sampling.Cost}
  {P : Assn} {Q : α → Assn} {p : Program} {st : State} {args : List Expr}
  {hf : Heap} {τ : α} {ω : Bits}

namespace Works
variable (W : Works w p f v m N R flip n h t T L encode bill P Q)
include W

theorem stream [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (pos : ℕ) :
    ∀ᵐ ω ∂coins, ∀ (i r : ℕ) (st : State) (args : List Expr) (hf : Heap),
      st.pos = pos + L.offset (skipBits pos ω) i →
      WordsOk w st →
      evalArgs w st args = some (v.args m N R flip n h t) →
      v.base+h+t < 2^w → Owned w hf (Assn.free v.base (h+t) * P) st →
      let x := L.stream (skipBits pos ω) i
      ∃ z k, Runs w p ω (.call r f args) st .normal z k ∧
        (k : ℝ≥0∞) ≤ bill ((L.rest^[i]) (skipBits pos ω)) +
          ((T + argsSize args + 23 : ℕ) : ℝ≥0∞) ∧
        z.pos = pos + L.offset (skipBits pos ω) (i+1) ∧
        z.regs = Function.update st.regs r 0 ∧ Owned w hf (Assn.list v.base (encode x) * Q x) z := by
  have he : ∀ᵐ σ ∂coins.map (skipBits pos), ∀ i,
      ∃ q, L.read (skipBits (L.offset σ i) σ) = some (q,L.stream σ i) ∧
        L.offset σ (i+1) = L.offset σ i + q := by
    rw [show coins.map (skipBits pos) = coins from coins_map_shift _]
    exact L.stream_offsets
  filter_upwards [ae_of_ae_map (measurable_skipBits pos).aemeasurable he] with ω hω
  intro i r st args hf hs hw hi ha ho
  obtain ⟨q,hq,hoff⟩ := hω i
  have hh : skipBits st.pos ω = skipBits (L.offset (skipBits pos ω) i) (skipBits pos ω) := by
    rw [hs]; funext j; exact congrArg ω (Nat.add_assoc _ _ _)
  obtain ⟨z,k,hr,hk,hz,hy,hpost⟩ := (W.run (ω := ω) r hw hi ha ho
    (hh ▸ hq : L.read (skipBits st.pos ω) = some (q,L.stream (skipBits pos ω) i))).bound
  rw [hh,← L.offset_eq] at hk
  exact ⟨z,k,hr,hk,by rw [hz,hs,hoff,Nat.add_assoc],hy,hpost⟩

theorem expected (args : List Expr) (pos : ℕ) :
    (∫⁻ ω, bill (skipBits pos ω) + ((T + argsSize args + 23 : ℕ) : ℝ≥0∞) ∂coins) ≤
      50*((h+1+(t+1) : ℕ):ℝ≥0∞) + ((T + argsSize args + 23 : ℕ) : ℝ≥0∞) := by
  rw [lintegral_add_right _ measurable_const,
    ←lintegral_map W.samples.budget.measurable (measurable_skipBits pos),
    show coins.map (skipBits pos) = coins from coins_map_shift _,
    lintegral_const,measure_univ,mul_one]
  exact add_le_add_left W.samples.budget.expected _

theorem tail (args : List Expr) (pos j : ℕ) :
    coins {ω | (12*(j:ℝ≥0∞)+26)*(h+1+(t+1) : ℕ) + ((T + argsSize args + 23 : ℕ) : ℝ≥0∞) <
      bill (skipBits pos ω) + ((T + argsSize args + 23 : ℕ) : ℝ≥0∞)} ≤
      ((h+1+(t+1) : ℕ):ℝ≥0∞) * 2⁻¹ ^ j := by
  refine le_trans ?_ ((coins_shift_preimage_le pos _).trans (W.samples.budget.tail j))
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_not_ge fun h => hω.not_ge (add_le_add_left h _)

end Works

local instance (N b : ℕ) : NeZero (perturbRange N b) :=
  ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

local instance (N : ℕ) : NeZero (classBudget N) := ⟨(classBudget_pos _).ne'⟩

/-- No null-set proviso is needed for ordinary trials. -/
theorem ordinary_all {A b : ℕ}
    (hr : Nat.clog 2 (perturbRange N b) ≤ w) (hc : Nat.clog 2 (classBudget N) ≤ w)
    {encode : AlgorithmTape (Fin m) N b A → List ℕ}
    {Q : AlgorithmTape (Fin m) N b A → Assn}
    (W : Works w p f v m N (perturbRange N b) flip (classBudget N) m (ordinaryCount N b A) T
      (ordinarySampler (Equiv.refl (Fin m)) hr A hc) encode bill P Q)
    (r : ℕ) (hw : WordsOk w st) (hw' : 1 < 2^w)
    (hi : evalArgs w st args = some (v.args m N (perturbRange N b) flip
      (classBudget N) m (ordinaryCount N b A)))
    (ha : v.base+m+ordinaryCount N b A < 2^w)
    (ho : Owned w hf (Assn.free v.base (m+ordinaryCount N b A) * P) st) (ω : Bits) :
    let t := ordinaryCount N b A
    let x := (ordinarySampler (Equiv.refl (Fin m)) hr A hc).value (skipBits st.pos ω)
    ∃ z k, Runs w p ω (.call r f args) st .normal z k ∧
      k ≤ 34*(m+t)+T+argsSize args+31 ∧ z.pos = st.pos+(m+t)*w ∧
      z.regs = Function.update st.regs r 0 ∧ Owned w hf (Assn.list v.base (encode x) * Q x) z := by
  let t := ordinaryCount N b A
  let order := Equiv.refl (Fin m)
  let L := ordinarySampler order hr A hc
  let σ := skipBits st.pos ω
  let e := roundOrder (trialRounds N b A-1+1)
  have h₁ := (Perturb.Sampled.indexed_read order hr σ perturb_modulus).1
  have h₂ := (Perturb.Sampled.indexed_read e hc (skipBits (m*w) σ) class_modulus).1
  have hs : L.read σ = some (m*w+t*w,
      (Perturb.Sampled.sample order hr σ,Perturb.Sampled.sample e hc (skipBits (m*w) σ))) :=
    ((indexed order hr).sequence_iff (indexed e hc)).mpr ⟨_,_,h₁,h₂,rfl⟩
  rw [←Nat.add_mul] at hs
  obtain ⟨d,z,k,hd,_,hcall,hk,hpost⟩ := W.run r hw hi ha ho hs
  have hw₀ : 0 < w := Nat.pos_of_ne_zero (by intro e; simp [e] at hw')
  have he : L.value σ = _ := congrArg Prod.snd (L.packet_read hs)
  have hz : d = m+t := (Nat.eq_of_mul_eq_mul_right hw₀ hd).symm
  dsimp only
  rw [show (ordinarySampler order hr A hc).value (skipBits st.pos ω) = _ from he]
  refine ⟨z,k,hcall,?_,hpost⟩
  rw [hz,charge,show argsSize sampleArgs = 6 by rfl] at hk
  omega

end GraphicMI.Ram.TrialSetup
