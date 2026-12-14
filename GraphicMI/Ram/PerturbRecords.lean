module

public import GraphicMI.Ram.PerturbTrial
public import GraphicMI.Ram.ConcreteRecords

/-!
# Cost columns consumed by the centroid networks

The ordinary program uses a sign column followed by a magnitude column.
In a split both columns put the entire left half before the right half.
This layout supplies both buffers without a copy or a permutation.
-/

@[expose] public section
namespace GraphicMI.Ram.Perturb

open WordRAM WordRAM.Sep LGraph

variable {n r m N b : ℕ} {E D : Type*} (f : Fin m ≃ D)
  (a : E → ℤ) (v : D → E) (dst : ℕ)

def doubled : Fin (m+m) ≃ D ⊕ D :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr f f)

def leftAddr (m dst : ℕ) := (dst,dst+m+m)
def rightAddr (m dst : ℕ) := (dst+m,dst+m+m+m)

theorem ofFn_doubled {α : Type*} (g : D ⊕ D → α) :
    List.ofFn (fun i => g (doubled f i)) =
      List.ofFn (fun i => g (.inl (f i))) ++ List.ofFn (fun i => g (.inr (f i))) := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    change g (doubled f (Fin.castAdd m i)) = _
    simp [doubled]
  · congr 1
    funext i
    rw [doubled,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]; rfl

theorem pair_mem (ξ : D → Fin (perturbRange N b)) :
    Assn.list dst (columns f (a ∘ v) N ξ) =
      (negCosts (perturb (a ∘ v) N ξ ∘ f) (dst,dst+m)).mem := by
  rw [columns,Assn.list_append,signs_length]
  rfl

def splitProfits (N : ℕ) (ξ : D ⊕ D → Fin (perturbRange N b)) :=
  perturb (Sum.elim (a ∘ v) (a ∘ v)) N ξ ∘ Equiv.sumCongr f f

theorem split_mem (ξ : D ⊕ D → Fin (perturbRange N b)) :
    let z := splitProfits f a v N ξ
    Assn.list dst (splitColumns (doubled f) v a N ξ) =
      (negCosts (z ∘ Sum.inl) (leftAddr m dst)).mem *
      (negCosts (z ∘ Sum.inr) (rightAddr m dst)).mem := by
  let z := splitProfits f a v N ξ
  let L := negCosts (z ∘ Sum.inl) (leftAddr m dst)
  let R := negCosts (z ∘ Sum.inr) (rightAddr m dst)
  let p := perturb (Sum.elim (a ∘ v) (a ∘ v)) N ξ
  have hs : signs (costs (doubled f) (Sum.elim (a ∘ v) (a ∘ v)) N ξ) =
      signs L.z ++ signs R.z := ofFn_doubled f (fun i => sign (-p i))
  have hm : mags (costs (doubled f) (Sum.elim (a ∘ v) (a ∘ v)) N ξ) =
      mags L.z ++ mags R.z := ofFn_doubled f (fun i => (-p i).natAbs)
  rw [splitColumns,columns,Assn.list_append,signs_length,hs,hm,Assn.list_append,
    Assn.list_append,signs_length,mags_length,← Nat.add_assoc]
  exact mul_mul_mul_comm _ _ _ _

variable {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (L : CentroidRoots.Side G T N) (R : CentroidRoots.Side H U N)
  (p q : SideAddr) (k l : ℕ)

/-- From the last columns of the sampled output to the ordinary or
scaled pair's concrete min-cost-flow instance. -/
theorem pair_records (ξ : D → Fin (perturbRange N b)) :
    let z := perturb (a ∘ v) N ξ ∘ f
    let C := negCosts z (dst,dst+m)
    let Z := L.pair R
    Assn.list dst (columns f (a ∘ v) N ξ) = C.mem ∧
      (Z.net k l z).toInstance Z.order.nodes Z.order.arcs =
        pairInstance (L.buffer p) (R.buffer q) C k l N :=
  ⟨pair_mem f a v dst ξ,L.pair_exact R p q _ k l _⟩

/-- The same two contiguous buffers can be reused in every split round.
The input has exactly the two sign and magnitude columns returned in
`scaled` and `scaled_real` with local order `doubled f`. -/
theorem split_records {s : ScaledState G G} (L : CentroidRoots.Side G s.1.val N)
    (R : CentroidRoots.Side G s.2.val N) (ξ : D ⊕ D → Fin (perturbRange N b)) :
    let z := splitProfits f a v N ξ
    let C := negCosts (z ∘ Sum.inl) (leftAddr m dst)
    let B := negCosts (z ∘ Sum.inr) (rightAddr m dst)
    let Z := L.split (s := s) R
    Assn.list dst (splitColumns (doubled f) v a N ξ) = C.mem * B.mem ∧
      (Z.net k l z).toInstance Z.order.nodes Z.order.arcs =
        splitInstance (L.buffer p) (R.buffer q) C B k l N :=
  ⟨split_mem f a v dst ξ,L.split_exact (s := s) R p q _ _ k l _⟩

end GraphicMI.Ram.Perturb
