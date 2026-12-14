module

public import GraphicMI.PotentialRecovery
public import GraphicMI.CouplingSize

/-!
# Encoding arbitrary integral transshipments

The imported library's incidence convention is outflow minus inflow.
The new source therefore has a positive entry in the demand list.
-/

@[expose] public section

namespace GraphicMI.CostNetwork

open MinCostFlow

variable {V A : Type*} {n m : ℕ} (N : CostNetwork V A)
  (d : V → ℤ) (ι : V ≃ Fin n) (σ : A ≃ Fin m)

def instanceD : Instance :=
  { N.toInstance ι σ with demand := List.ofFn (fun i => d (ι.symm i)) }

theorem instanceD_valid : (N.instanceD d ι σ).IsValid :=
  ⟨(N.toInstance_valid ι σ).1, by simp [instanceD, toInstance]⟩

@[simp] theorem instanceD_m : (N.instanceD d ι σ).m = m := N.toInstance_m ι σ

@[simp] theorem instanceD_d (x : V) : (N.instanceD d ι σ).d (ι x) = d x := by
  simp [instanceD, Instance.d, List.getD_eq_getElem?_getD, (ι x).isLt]

def outputD (g : A → ℕ) : List ℕ :=
  let I := N.instanceD d ι σ
  1 :: (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (g (N.arcIndex ι σ j))

theorem instanceD_capacity {U : ℕ} (hu : ∀ a, N.cap a ≤ U) (hd : ∀ v, (d v).natAbs ≤ U) :
    (N.instanceD d ι σ).maxCapacity ≤ U := by
  apply fold_max_le
  intro x hx
  rcases List.mem_append.mp hx with he | hr
  · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he'
    simpa [numberedEdge] using hu (σ.symm j)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact hd _

variable [Fintype A] [DecidableEq V]

theorem sends_iff (g : A → ℕ) :
    (N.instanceD d ι σ).IsFeasible (N.onList ι σ g) ↔ N.Sends d g := by
  have cut (x : V) :
      (∑ j, ((N.instanceD d ι σ).edge j).b (ι x) * N.onList ι σ g j) =
        (MaxFlow.balance N.tail N.head g x : ℝ) :=
    N.incidence_eq_balance ι σ g x
  have edge (j : Fin (N.instanceD d ι σ).m) :
      (N.instanceD d ι σ).edge j = N.numberedEdge ι (N.arcIndex ι σ j) :=
    N.toInstance_edge ι σ j
  constructor
  · rintro ⟨hbal, hcap⟩
    constructor
    · intro a
      obtain ⟨j, rfl⟩ := (N.arcIndex ι σ).surjective a
      have hh := (hcap j).2
      rw [edge j] at hh
      simpa [onList, numberedEdge] using hh
    · intro x
      have h := hbal (ι x)
      rw [cut, instanceD_d] at h
      exact_mod_cast h
  · rintro ⟨hcap, hbal⟩
    constructor
    · intro j
      obtain ⟨x, rfl⟩ := ι.surjective j
      rw [cut, hbal, instanceD_d]
    · intro j
      simp [onList, edge, numberedEdge, hcap]

theorem best_of_answer {out : List ℕ} (hex : ∃ g, N.Sends d g)
    (h : (N.instanceD d ι σ).IsCorrectAnswer out) :
    ∃ f, N.Best d f ∧ out = N.outputD d ι σ f := by
  obtain ⟨g, hg⟩ := hex
  rcases h with ⟨_, h⟩ | ⟨f, h, rfl⟩
  · exact (h _ ((N.sends_iff d ι σ g).mpr hg)).elim
  let u := fun a => (f ((N.arcIndex ι σ).symm a)).toNat
  have eq : f = (fun j => (u (N.arcIndex ι σ j) : ℤ)) := by
    funext j
    have hn : 0 ≤ f j := by
      have lo := (h.1.2 j).1
      have edge : (N.instanceD d ι σ).edge j =
          N.numberedEdge ι (N.arcIndex ι σ j) := N.toInstance_edge ι σ j
      rw [edge] at lo
      exact Int.cast_le.mp lo
    unfold u
    rw [(N.arcIndex ι σ).symm_apply_apply j, Int.toNat_of_nonneg hn]
  have hreal : (fun j => (f j : ℝ)) = N.onList ι σ u := by
    rw [eq]
    funext j
    exact Int.cast_natCast _
  rw [hreal] at h
  refine ⟨u, ⟨(N.sends_iff d ι σ u).mp h.1, ?_⟩, ?_⟩
  · intro u' hu'
    have le := h.2 (N.onList ι σ u') ((N.sends_iff d ι σ u').mpr hu')
    have cost (x : A → ℕ) :
        (N.instanceD d ι σ).cost (N.onList ι σ x) = (N.value x : ℝ) :=
      N.toInstance_cost ι σ x
    rw [cost, cost] at le
    exact Int.cast_le.mp le
  · rw [eq]
    rfl

end GraphicMI.CostNetwork
