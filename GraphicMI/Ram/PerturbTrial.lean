module

public import GraphicMI.Ram.RankSample

/-!
# Aligning the two output columns with the mathematical trial

The local-to-global map may be noninjective. The two copies of a label
in a scaled split share the original score and get separate perturbations.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb

open WordRAM

variable {n m N b w A d K : ℕ} {E X : Type*} [Fintype X] [DecidableEq X]
  (f : Fin n ≃ E) (order : Fin m ≃ X) (v : X → E) (ω : Bits)

def localIds (j : Fin m) : Fin n := f.symm (v (order j))

def costs (a : X → ℤ) (N : ℕ) (ξ : X → Fin (perturbRange N b)) (j : Fin m) :=
  -perturb a N ξ (order j)

def columns (a : X → ℤ) (N : ℕ) (ξ : X → Fin (perturbRange N b)) :=
  signs (costs order a N ξ) ++ mags (costs order a N ξ)

omit [Fintype X] [DecidableEq X] in
theorem columns_eq (a : E → ℤ) (ξ : X → Fin (perturbRange N b)) :
    let y := objective (a ∘ f) (localIds f order v) (ξ ∘ order) false N
    signs y ++ mags y = columns order (a ∘ v) N ξ := by
  have h : objective (a ∘ f) (localIds f order v) (ξ ∘ order) false N =
      costs order (a ∘ v) N ξ :=
    funext (objective_reindex f order v a ξ)
  rw [h]; rfl

local instance (N b : ℕ) : NeZero (perturbRange N b) :=
  ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩

/-- The labels may be the live labels left by loop preprocessing.
The entire first projection of the accepted or rejected tape is kept. -/
theorem algorithm {τ : AlgorithmTape X N b A} {q : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hw : width N b d ≤ w)
    (hc : Nat.clog 2 (classBudget N) ≤ w)
    (hr : (algorithmSampler order (Sampled.sampler_fits hN hw) A hc).read ω = some (q,τ))
    (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ N^d) :
    let id := localIds f order v
    let xs := Sampled.input (a ∘ f) id false N (perturbRange N b)
    let ys := xs ++ draws (τ.1 ∘ order) ++ columns order (a ∘ v) N τ.1
    ∃ t, RunsTo w Sampled.prog xs ω ys t ∧ t ≤ 134*m+142 := by
  obtain ⟨x,y⟩ := τ
  have hx := (Sampled.read_first ω order (Sampled.sampler_fits hN hw)
    (RangeSampler.indexed _ hc) (Sampled.dyadic N b) (q := q) (x := x) (y := y) hr).1
  have h := Sampled.runs (a ∘ f) (localIds f order v) false ω order hN hn hm
    (fun i => ha _) hw
  rw [← hx,Signed.output,List.append_assoc,columns_eq] at h
  exact h

section Split

variable {D : Type*} [Fintype D] [DecidableEq D] (g : Fin m ≃ (D ⊕ D)) (j : D → E)
  (a : E → ℤ)

def splitIds := localIds f g (Sum.elim j j)

def splitColumns (N : ℕ) (ξ : D ⊕ D → Fin (perturbRange N b)) :=
  columns g (Sum.elim (a ∘ j) (a ∘ j)) N ξ

omit [Fintype D] [DecidableEq D] in
theorem splitColumns_eq (ξ : D ⊕ D → Fin (perturbRange N b)) :
    columns g (a ∘ Sum.elim j j) N ξ = splitColumns g j a N ξ := by
  have he : a ∘ Sum.elim j j = Sum.elim (a ∘ j) (a ∘ j) := by funext i; cases i <;> rfl
  rw [he]; rfl

theorem scaled {τ : ScaledInput (D ⊕ D) K N b A} {q : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hw : width N b d ≤ w)
    (hk : Nat.clog 2 K ≤ w)
    (hr : (scaledSampler g (Sampled.sampler_fits hN hw) A hk).read ω = some (q,τ))
    (ha : ∀ e, (a e).natAbs ≤ N^d) :
    let id := splitIds f g j
    let xs := Sampled.input (a ∘ f) id false N (perturbRange N b)
    let ys := xs ++ draws (τ.1 ∘ g) ++ splitColumns g j a N τ.1
    ∃ t, RunsTo w Sampled.prog xs ω ys t ∧ t ≤ 134*m+142 := by
  obtain ⟨x,y⟩ := τ
  have hx := (Sampled.read_first ω g (Sampled.sampler_fits hN hw)
    ((RangeSampler.exactRange w K hk).many _) (Sampled.dyadic N b)
    (q := q) (x := x) (y := y) hr).1
  have h := Sampled.runs (a ∘ f) (localIds f g (Sum.elim j j)) false ω g hN hn hm
    (fun i => ha _) hw
  rw [← hx,Signed.output,List.append_assoc,columns_eq,splitColumns_eq] at h
  exact h

variable [Fintype E] (u : E → ℝ) (weight : Bool)

theorem scaled_real {τ : ScaledInput (D ⊕ D) K N b A} {q : ℕ}
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hk : Nat.clog 2 K ≤ width N b 1)
    (hr : (scaledSampler g (Sampled.sampler_fits hN (le_refl (width N b 1))) A hk).read ω =
      some (q,τ)) :
    let id := splitIds f g j
    let oracle := Rank.oracle (if weight then Rank.weights f u else Rank.costs f u)
    let a := if weight then weightScore u else costScore u
    let xs := RankSample.input id weight N (perturbRange N b)
    let ys := xs ++ draws (τ.1 ∘ g) ++ splitColumns g j a N τ.1
    ∃ t log, RunsToO oracle (width N b 1) RankSample.prog () xs ω ys () t ∧
      RunsToO oracle.withLog (width N b 1) RankSample.prog ((),[]) xs ω ys ((),log) t ∧
      log.length ≤ t ∧ t ≤ 1800*(N+1)*(Nat.log 2 N+1)+34*m+20 := by
  obtain ⟨x,y⟩ := τ
  have hx := (Sampled.read_first ω g (Sampled.sampler_fits hN (le_refl (width N b 1)))
    ((RangeSampler.exactRange _ K hk).many _) (Sampled.dyadic N b)
    (q := q) (x := x) (y := y) hr).1
  have h : RankSample.Result (localIds f g (Sum.elim j j)) weight ω g
      (if weight then Rank.weights f u else Rank.costs f u)
      ((if weight then weightScore u else costScore u) ∘ f) b hN := by
    cases weight
    · exact RankSample.real_costs _ ω g b f u hN hn hm
    · exact RankSample.real_weights _ ω g b f u hN hn hm
  unfold RankSample.Result at h
  dsimp only at h
  rw [← hx,output,List.append_assoc,columns_eq,splitColumns_eq] at h
  exact h

end Split
end GraphicMI.Ram.Perturb
