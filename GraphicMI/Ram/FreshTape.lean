module

public import GraphicMI.Ram.FreshCost
public import GraphicMI.Ram.TrialSetupLaw

/-! # Exact trial samplers for fresh pair and split requests -/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open Adaptive WordRAM Sampling

inductive Shape
  | pair (m : ℕ)
  | split (m : ℕ)

def Shape.edges : Shape → ℕ
  | .pair m => m
  | .split m => m

def Shape.length : Shape → ℕ
  | .pair m => m
  | .split m => m+m

def Shape.Label : Shape → Type
  | .pair m => Fin m
  | .split m => Fin m ⊕ Fin m

instance (s : Shape) : Fintype s.Label := by
  cases s <;> simp only [Shape.Label] <;> infer_instance

instance (s : Shape) : DecidableEq s.Label := by
  cases s <;> simp only [Shape.Label] <;> infer_instance

def Shape.order : (s : Shape) → Fin s.length ≃ s.Label
  | .pair _ => Equiv.refl _
  | .split m => TrialSetup.splitOrder m

/-- The request describes a range and two lengths. There is no lookup
by selected set and no access to any bits inside this description. -/
structure Query (N : ℕ) where
  shape : Shape
  k : ℕ
  l : ℕ
  hk : 0 < k
  hl : 0 < l
  uk : k ≤ N
  ul : l ≤ N

variable {N b d w A : ℕ}

def size (q : Query N) := q.shape.edges+1

abbrev Tape (b A : ℕ) (q : Query N) :=
  ScaledInput q.shape.Label (scaledAlphabet q.k q.l N) N b A

instance (q : Query N) : Nonempty (Tape b A q) := by
  let _ : NeZero (scaledAlphabet q.k q.l N) := ⟨(scaledAlphabet_pos q.hk q.hl _).ne'⟩
  exact scaledInput_nonempty _ _ _ _ _

structure Settings (N b d w : ℕ) : Prop where
  big : 2 ≤ N
  word : TrialParams.width N b d ≤ w

namespace Settings

variable (s : Settings N b d w)

include s

theorem perturb : Nat.clog 2 (perturbRange N b) ≤ w := (TrialSetup.widths s.big s.word).2.1

theorem alphabet (q : Query N) : Nat.clog 2 (scaledAlphabet q.k q.l N) ≤ w :=
  TrialDraw.range_fits (TrialDraw.scaled_modulus s.big q.hk q.hl q.uk q.ul s.word)

noncomputable def sampler (s : Settings N b d w) (A : ℕ) : Source (Tape (N := N) b A) :=
  fun q => scaledSampler q.shape.order s.perturb A (s.alphabet q)

noncomputable def bill (s : Settings N b d w) (A : ℕ) (q : Query N) : Cost :=
  arrays q.shape.order s.perturb (s.alphabet q) (scaledAlphabet_pos q.hk q.hl _) (rounds N b A)

theorem budget (A : ℕ) (q : Query N) :
    Sampling.Budget (s.bill A q) (q.shape.length + 1 + (rounds N b A + 1)) :=
  arrays_budget _ _ _ _ _

theorem work {β : Type*} {n : ℕ} {t : Tree (Tape (N := N) b A) β} (h : Bound size t n) :
    Sampling.Budget (sampling (s.sampler A) (s.bill A) t) ((rounds N b A + 2)*n) := by
  refine Bound.budget _ _ (h.scale _ ?_) (s.budget A)
  intro q
  unfold size
  have : q.shape.length ≤ 2*q.shape.edges := by cases q.shape <;> simp [Shape.length,Shape.edges] <;> omega
  nlinarith

end Settings
end GraphicMI.Ram.Fresh
