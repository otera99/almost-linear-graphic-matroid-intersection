module

public import GraphicMI.AdaptiveLaw

/-! Transfer to equivalent finite product spaces and charge all the logged requests. -/

@[expose] public section

namespace GraphicMI.Adaptive

open MeasureTheory WordRAM Restart
open scoped ENNReal

universe u v z z'
variable {ι : Type u} {T : ι → Type v} {β : Type z} {γ : Type z'}

namespace Tree

theorem log_bind (t : Tree T β) (f : β → Tree T γ) (τ : Table T) :
    ((t.bind f).logged.eval τ).2 =
      (t.logged.eval τ).2 ++ ((f (t.eval τ)).logged.eval τ).2 := by
  induction t with
  | ret => simp [bind,logged,eval]
  | ask i next ih =>
    rw [bind,logged,eval,eval_bind,eval,logged,eval,eval_bind,eval]
    exact congrArg (List.cons ⟨i,τ i⟩) (ih (τ i))

def weight (t : Tree T β) (w : ι → ℕ) (τ : Table T) :=
  (((t.logged.eval τ).2.map fun p => w p.1)).sum

theorem weight_ret (x : β) (w : ι → ℕ) (τ : Table T) : (ret x).weight w τ = 0 := rfl

theorem weight_bind (t : Tree T β) (f : β → Tree T γ) (w : ι → ℕ) (τ : Table T) :
    (t.bind f).weight w τ = t.weight w τ + (f (t.eval τ)).weight w τ := by
  simp only [weight,log_bind,List.map_append,List.sum_append]

theorem weight_ask (i : ι) (f : T i → Tree T β) (w : ι → ℕ) (τ : Table T) :
    (ask i f).weight w τ = w i + (f (τ i)).weight w τ := by
  rw [weight,logged,eval,eval_bind,eval]
  rfl

end Tree

section Transfer

variable {D A : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem uniform_equiv (e : A ≃ D) (B : D → Prop) :
    uniform A {x | B (e x)} = uniform D {y | B y} := by
  rw [count,count,Fintype.card_congr e,e.sum_comp (fun y => charge (B y))]

theorem uniform_prod (B : A → D → Prop) :
    (∑ a : A, uniform A {a} * uniform D {d | B a d}) =
      uniform (A × D) {p | B p.1 p.2} := by
  have hx (x : A) : uniform A {x} = (Fintype.card A : ℝ≥0∞)⁻¹ :=
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)
  simp only [hx,count,← Finset.mul_sum,← Finset.sum_mul,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.cast_mul]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
  ac_rfl

end Transfer

variable [DecidableEq ι] [Fintype ι] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] (P : Source T)
  {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- An independently sampled initial problem may choose all subsequent queries. -/
theorem first_law (S : PrefixSampler A) (trees : A → Tree T β) (B : β → Prop) :
    coins {ω | B ((trees (S.value ω)).online P [] (S.rest ω))} =
      uniform (A × Table T) {p | B ((trees p.1).eval p.2)} := by
  let E := fun a => {ω | B ((trees a).online P [] ω)}
  have he := branch_law S E (fun a => ((trees a).online_law P [] B).1)
  refine he.2.trans (Eq.trans ?_ (uniform_prod (fun a τ => B ((trees a).eval τ))))
  exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ((trees a).law P B)

omit [Fintype ι] in
theorem first_realized (S : PrefixSampler A) (trees : A → Tree T β) :
    ∀ᵐ ω ∂coins, ∃ q r,
      S.read ω = some (q,S.value ω) ∧
      (trees (S.value ω)).read P [] (skipBits q ω) =
        some (r,(trees (S.value ω)).online P [] (S.rest ω)) := by
  have hall : ∀ᵐ ω ∂coins, ∀ a, ∃ r, (trees a).read P [] (S.rest ω) =
      some (r,(trees a).online P [] (S.rest ω)) := by
    rw [ae_all_iff]
    intro a
    have h := (trees a).realized P []
    rw [← S.rest_law] at h
    exact ae_of_ae_map S.measurable_rest.aemeasurable h
  filter_upwards [S.done,hall] with ω hω ha
  obtain ⟨q,x,hq⟩ := hω
  have hx : S.value ω = x := by rw [PrefixSampler.value,S.packet_read hq]
  have he : S.rest ω = skipBits q ω := by rw [PrefixSampler.rest,S.packet_read hq]
  obtain ⟨r,hr⟩ := ha x
  rw [hx]
  exact ⟨q,r,hq,by rwa [← he]⟩

end GraphicMI.Adaptive
