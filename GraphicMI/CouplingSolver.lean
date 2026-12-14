module

public import GraphicMI.Coupling
public import GraphicMI.Flow

/-!
# Realizing finite cost networks by the external circulation solver

An enumeration of vertices and an enumeration of arcs determine a list
instance. The solver output is the vector of actual nonnegative flows in
arc order. The time bound covers the solver on the encoded list.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

open MinCostFlow WordRAM Filter Topology

universe u v
variable {V : Type u} {A : Type v} {n m : ℕ}
variable (N : CostNetwork V A) (ι : V ≃ Fin n) (σ : A ≃ Fin m)

def numberedEdge (a : A) : Edge where
  tail := ι (N.tail a)
  head := ι (N.head a)
  lower := 0
  upper := N.cap a
  cost := N.cost a

def toInstance : Instance where
  n := n
  edges := List.ofFn fun j => N.numberedEdge ι (σ.symm j)
  demand := List.replicate n 0

@[simp] theorem toInstance_m : (N.toInstance ι σ).m = m := by simp [Instance.m, toInstance]

theorem toInstance_valid : (N.toInstance ι σ).IsValid := by
  constructor
  · intro edge h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨(ι (N.tail (σ.symm j))).isLt, (ι (N.head (σ.symm j))).isLt⟩
  · simp [toInstance]

@[simp] theorem toInstance_d (j : ℕ) : (N.toInstance ι σ).d j = 0 := by
  simp only [Instance.d, toInstance, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The arc at each position of the encoded list. The cast reflects only
the equality between the length of the list and the size of the arc type. -/
def arcIndex : Fin (N.toInstance ι σ).m ≃ A :=
  (finCongr (N.toInstance_m ι σ)).trans σ.symm

theorem toInstance_edge (j : Fin (N.toInstance ι σ).m) :
    (N.toInstance ι σ).edge j = N.numberedEdge ι (N.arcIndex ι σ j) := by
  unfold Instance.edge
  simp only [toInstance, List.getElem_ofFn]
  rfl

def output (g : A → ℕ) : List ℕ :=
  let I := N.toInstance ι σ
  1 :: (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (g (N.arcIndex ι σ j))

noncomputable def onList (g : A → ℕ) (j : Fin (N.toInstance ι σ).m) : ℝ :=
  g (N.arcIndex ι σ j)

variable [Fintype A]

theorem toInstance_cost (g : A → ℕ) :
    (N.toInstance ι σ).cost (N.onList ι σ g) = (N.value g : ℝ) := by
  rw [Instance.cost, value, Int.cast_sum]
  refine Fintype.sum_equiv (N.arcIndex ι σ) _ _ fun j => ?_
  simp [toInstance_edge, numberedEdge, onList]

variable [DecidableEq V]

theorem incidence_eq_balance (g : A → ℕ) (x : V) :
    (∑ j, ((N.toInstance ι σ).edge j).b (ι x) * N.onList ι σ g j) =
      (MaxFlow.balance N.tail N.head g x : ℝ) := by
  rw [MaxFlow.balance, Int.cast_sum]
  refine Fintype.sum_equiv (N.arcIndex ι σ) _ _ fun j => ?_
  simp only [toInstance_edge, numberedEdge, Edge.b, Fin.val_inj, Equiv.apply_eq_iff_eq,
    onList, Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero]
  have term (a : V) (y : ℝ) :
      (if x = a then (1 : ℝ) else 0) * y = (if a = x then y else 0) := by
    by_cases h : x = a
    · subst a; simp
    · simp [h, Ne.symm h]
  rw [sub_mul, term, term]

theorem toInstance_feasible (g : A → ℕ) :
    (N.toInstance ι σ).IsFeasible (N.onList ι σ g) ↔ N.Circulation g := by
  constructor
  · rintro ⟨hbal, hcap⟩
    constructor
    · intro a
      obtain ⟨j, rfl⟩ := (N.arcIndex ι σ).surjective a
      simpa [onList, toInstance_edge, numberedEdge] using (hcap j).2
    · intro x
      have h := hbal (ι x)
      rw [incidence_eq_balance, toInstance_d] at h
      exact_mod_cast h
  · rintro ⟨hcap, hbal⟩
    constructor
    · intro j
      obtain ⟨x, rfl⟩ := ι.surjective j
      rw [incidence_eq_balance, hbal, toInstance_d]
    · intro j
      simp [onList, toInstance_edge, numberedEdge, hcap]

/-- Integrality is part of the external solver specification. Its stronger
optimality guarantee against real flows implies the integral comparison. -/
theorem of_minCostFlow (f : Fin (N.toInstance ι σ).m → ℤ)
    (h : (N.toInstance ι σ).IsMinCostFlow fun j => (f j : ℝ)) :
    ∃ g : A → ℕ, N.Minimizes g ∧ f = (fun j => (g (N.arcIndex ι σ j) : ℤ)) := by
  let g := fun a => (f ((N.arcIndex ι σ).symm a)).toNat
  have hf : f = (fun j => (g (N.arcIndex ι σ j) : ℤ)) := by
    funext j
    have hnonneg : 0 ≤ f j := by
      have hlow := (h.1.2 j).1
      rw [toInstance_edge] at hlow
      exact Int.cast_le.mp hlow
    simp only [g, Equiv.symm_apply_apply, Int.toNat_of_nonneg hnonneg]
  have hreal : (fun j => (f j : ℝ)) = N.onList ι σ g := by
    rw [hf]
    funext j
    exact Int.cast_natCast _
  rw [hreal] at h
  refine ⟨g, ⟨(N.toInstance_feasible ι σ g).mp h.1, ?_⟩, hf⟩
  intro h' hh'
  have hle := h.2 (N.onList ι σ h') ((N.toInstance_feasible ι σ h').mpr hh')
  rw [toInstance_cost, toInstance_cost] at hle
  exact Int.cast_le.mp hle

/-- The solver acts on the encoded instance, with the exact output format
of the external library. This does not include constructing the input list. -/
def Solves (P : Program) (c : ℕ) (K : ℝ) (ε : ℕ → ℝ) : Prop :=
  let I := N.toInstance ι σ
  ∀ ω, ∃ (g : A → ℕ) (steps : ℕ),
    RunsTo (wordSize c I.encode) P I.encode ω (N.output ι σ g) steps ∧
    N.Minimizes g ∧ (steps : ℝ) ≤ timeBound K ε I

/-- The same program works for all finite cost networks and all choices of
their vertex and arc numberings. -/
theorem solver_of_circulation (h : CirculationStatement) :
    ∃ (P : Program) (c : ℕ) (K : ℝ) (ε : ℕ → ℝ),
      P.IsDeterministic ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ {V : Type u} {A : Type v} [Fintype A] [DecidableEq V] {n m : ℕ}
        (N : CostNetwork V A) (ι : V ≃ Fin n) (σ : A ≃ Fin m), N.Solves ι σ P c K ε := by
  obtain ⟨P, c, K, ε, det, lim, solve⟩ := h
  refine ⟨P, c, K, ε, det, lim, ?_⟩
  intro V A _ _ n m N ι σ ω
  have hlo (j : Fin (N.toInstance ι σ).m) : ((N.toInstance ι σ).edge j).lower = 0 := by
    rw [toInstance_edge]
    rfl
  have hhi (j : Fin (N.toInstance ι σ).m) : 0 ≤ ((N.toInstance ι σ).edge j).upper := by
    simp [toInstance_edge, numberedEdge]
  obtain ⟨f, steps, hrun, hmin, htime⟩ := solve _ (N.toInstance_valid ι σ)
    (fun j => N.toInstance_d ι σ j) hlo hhi ω
  obtain ⟨g, hg, rfl⟩ := N.of_minCostFlow ι σ f hmin
  exact ⟨g, steps, hrun, hg, htime⟩

end GraphicMI.CostNetwork
