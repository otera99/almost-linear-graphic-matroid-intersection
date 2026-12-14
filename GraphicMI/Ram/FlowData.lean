module

public import GraphicMI.Ram.CodecTime
public import GraphicMI.SupplySolver

/-! The nonnegative arithmetic on the host suffices for decoding every
arc of either optimizer, including the transshipment used for prices. -/

@[expose] public section
namespace GraphicMI
open WordRAM MinCostFlow

namespace Ram

def Readback (I : Instance) (out xs : List ℕ) : Prop :=
  out = 1 :: flowWords I.limbWidth xs ∧ xs.length = I.m ∧ ∀ x ∈ xs, x ≤ I.maxCapacity

theorem Readback.ready {I : Instance} {out xs : List ℕ} (h : Readback I out xs)
    {w : ℕ} (hu : I.maxCapacity < 2^w) :
    ∀ x ∈ xs, x < 2^w ∧ (Nat.digits (2^I.limbWidth) x).length ≤ w := by
  intro x hx
  have ht := (h.2.2 x hx).trans_lt hu
  have hbase : 1 < 2^I.limbWidth := lt_of_le_of_lt (Nat.succ_pos _) Nat.lt_two_pow_self
  refine ⟨ht,(Nat.digits_length_le_iff hbase x).mpr (ht.trans_le ?_)⟩
  exact Nat.pow_le_pow_left hbase _

theorem upper_le_max (I : Instance) (j : Fin I.m) :
    (I.edge j).upper.natAbs ≤ I.maxCapacity := by
  have he : I.edge j ∈ I.edges := List.getElem_mem j.isLt
  exact (le_max_right (I.edge j).lower.natAbs _).trans
    (le_fold_max (List.mem_append_left _ (List.mem_map_of_mem he)))

theorem readable {I : Instance} (g : Fin I.m → ℕ)
    (h : ∀ j, g j ≤ (I.edge j).upper.natAbs) :
    Readback I (1 :: (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (g j))
      ((List.finRange I.m).map g) := by
  refine ⟨by simp only [flowWords,List.flatMap_map],by simp,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact (h j).trans (upper_le_max I j)

end Ram

namespace CostNetwork

variable {V A : Type*} {n m : ℕ} (P : CostNetwork V A) (ι : V ≃ Fin n) (σ : A ≃ Fin m)

def arcValues (f : A → ℕ) :=
  (List.finRange (P.toInstance ι σ).m).map fun j => f (P.arcIndex ι σ j)

theorem arcValues_get (f : A → ℕ) (j : Fin (P.toInstance ι σ).m) :
    (P.arcValues ι σ f)[j.val]'(by simp only [arcValues,List.length_map,List.length_finRange]; exact j.isLt) = f (P.arcIndex ι σ j) := by
  simp [arcValues]

theorem output_readback {g : A → ℕ} (hg : ∀ i, g i ≤ P.cap i) :
    Ram.Readback (P.toInstance ι σ) (P.output ι σ g) (P.arcValues ι σ g) := by
  apply Ram.readable
  intro j
  rw [toInstance_edge]
  simpa only [numberedEdge,Int.natAbs_natCast] using hg (P.arcIndex ι σ j)

theorem outputD_readback (d : V → ℤ) {g : A → ℕ} (hg : ∀ i, g i ≤ P.cap i) :
    Ram.Readback (P.instanceD d ι σ) (P.outputD d ι σ g) (P.arcValues ι σ g) := by
  apply Ram.readable
  intro j
  change Fin (P.toInstance ι σ).m at j
  change g (P.arcIndex ι σ j) ≤ ((P.toInstance ι σ).edge j).upper.natAbs
  rw [toInstance_edge]
  simpa only [numberedEdge,Int.natAbs_natCast] using hg (P.arcIndex ι σ j)

end CostNetwork
end GraphicMI
