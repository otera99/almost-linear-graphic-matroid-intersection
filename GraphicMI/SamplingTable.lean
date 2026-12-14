module

public import GraphicMI.AdaptiveCost
public import GraphicMI.AdaptiveSplit

/-!
# Sampling costs of the two arrays of a split request

Perturbations come first. The sequence of round choices starts exactly
at the end of the perturbation read. Costs count the steps of both RAM
array-filling programs, including each unsuccessful range draw.
-/

@[expose] public section
namespace GraphicMI.Sampling
open LGraph Adaptive

variable {E : Type*} [DecidableEq E] {N b A w d m : ℕ}

section Batch

variable [Fintype E] (order : Fin d ≃ E) (hp : Nat.clog 2 (perturbRange N b) ≤ w)
  (hm : Nat.clog 2 m ≤ w)

local instance (N b : ℕ) : NeZero (perturbRange N b) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

noncomputable def arrays (h : 0 < m) (t : ℕ) : Cost :=
  let _ : NeZero m := ⟨h.ne'⟩
  fun ω =>
  Ram.SampleRegs.steps hp d 0 ω +
    Ram.SampleRegs.steps hm t 0 ((RangeSampler.indexed order hp).rest ω)

theorem arrays_budget (h : 0 < m) (t : ℕ) :
    Budget (arrays order hp hm h t) (d+1+(t+1)) := by
  let _ : NeZero m := ⟨h.ne'⟩
  exact (Budget.array hp d 0).add ((Budget.array hm t 0).suffix (RangeSampler.indexed order hp))

end Batch

def rounds (N b A : ℕ) := scaledRounds N b A - 1 + 1

def factor (N b A : ℕ) := rounds N b A + 2

variable (order : ∀ S : Finset E, Fin (Fintype.card (↥S ⊕ ↥S)) ≃ (↥S ⊕ ↥S))
  (hp : Nat.clog 2 (perturbRange N b) ≤ w)
  (hm : ∀ j, 2 ≤ j → j ≤ N → Nat.clog 2 (scaledAlphabet (j/2) (j-j/2) N) ≤ w)

noncomputable def layerWork (A : ℕ) (i : LayerKey E N d) : Cost :=
  arrays (order i.2.1) hp (hm i.2.2.val.val i.2.2.property (Nat.le_of_lt_succ i.2.2.val.isLt))
    (scaledAlphabet_pos (by have h := i.2.2.property; omega) (by have h := i.2.2.property; omega) N)
    (rounds N b A)

theorem layerWork_budget (i : LayerKey E N d) :
    Budget (layerWork order hp hm A i) (factor N b A * cellSize i) := by
  have hk := i.2.2.property
  unfold layerWork
  apply Budget.mono (arrays_budget (order i.2.1) hp (hm i.2.2.val.val hk (Nat.le_of_lt_succ i.2.2.val.isLt))
    (scaledAlphabet_pos (by omega) (by omega) N) (rounds N b A))
  rw [Fintype.card_sum,Fintype.card_coe]
  unfold factor cellSize
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.two_mul]
  omega

end GraphicMI.Sampling

namespace GraphicMI.Adaptive.Tree
open Sampling

variable {ι β : Type*} {T : ι → Type*} [DecidableEq ι] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
  (P : Source T) (C : ι → Cost) (w : ι → ℕ) (f : ℕ) (hc : ∀ i, Budget (C i) (f*w i))

omit [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] in
theorem scale_weight (t : Tree T β) (τ : Table T) :
    t.weight (fun i => f*w i) τ = f * t.weight w τ := by
  induction t with
  | ret => simp [weight_ret]
  | ask i next ih => rw [weight_ask, weight_ask, ih, Nat.mul_add]

include hc in
theorem scaled_budget (t : Tree T β) (n : ℕ) (bound : ∀ τ, t.weight w τ ≤ n) :
    Budget (t.sampling P C []) (f*n) := by
  apply t.trial_budget P C _ hc
  intro τ
  rw [t.scale_weight]
  exact Nat.mul_le_mul_left f (bound τ)

end GraphicMI.Adaptive.Tree
