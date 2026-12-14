module

public import GraphicMI.Coupling
public import GraphicMI.Perturbation

/-!
# Tight cut at a maximum-flow return arc

Zeroing one return arc of a circulation gives a source-sink flow.
A one-unit augmentation would increase the return arc, so the residual
cut supplied by the augmentation theorem must be tight. The resulting
cut is stated in the original network since the return arc enters it.
-/

@[expose] public section

namespace GraphicMI

namespace CostNetwork

variable {V A : Type*} [DecidableEq V] [Fintype A] (N : CostNetwork V A)

private theorem change_arc [DecidableEq A] (g : A → ℕ) (a : A) (n : ℕ) (v : V) :
    MaxFlow.balance N.tail N.head (Function.update g a n) v -
      MaxFlow.balance N.tail N.head g v =
    (if N.tail a = v then (n : ℤ) - g a else 0) -
    (if N.head a = v then (n : ℤ) - g a else 0) := by
  unfold MaxFlow.balance
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · rw [Function.update_self]
    split <;> split <;> omega
  · intro b _ hba
    rw [Function.update_of_ne hba, sub_self]
  · simp

theorem return_cut [Fintype V] (g : A → ℕ) (a : A) (hg : N.Circulation g)
    (hcap : g a < N.cap a) (hmax : ∀ f, N.Circulation f → f a ≤ g a) :
    ∃ S : Finset V, N.head a ∈ S ∧ N.tail a ∉ S ∧ MaxFlow.cut N.tail N.head N.cap S = g a := by
  classical
  let cap := Function.update N.cap a 0
  let f := Function.update g a 0
  have hf (b : A) : f b ≤ cap b := by
    by_cases hb : b = a
    · subst b; simp [f, cap]
    · simpa [f, cap, Function.update_of_ne hb] using hg.1 b
  have hbal (v : V) : MaxFlow.balance N.tail N.head f v =
      (if N.head a = v then (g a : ℤ) else 0) - (if N.tail a = v then (g a : ℤ) else 0) := by
    have h := N.change_arc g a 0 v
    rw [hg.2 v, sub_zero] at h
    unfold f
    rw [h]
    split <;> split <;> omega
  rcases MaxFlow.augment_or_cut N.tail N.head cap f (N.head a) (N.tail a) hf with
    ⟨h, hh, hb⟩ | ⟨S, hs, ht, he⟩
  · have hzero : h a = 0 := Nat.eq_zero_of_le_zero (by simpa [cap] using hh a)
    let h' := Function.update h a (g a + 1)
    have hc : N.Circulation h' := by
      constructor
      · intro b
        by_cases hba : b = a
        · subst b
          simpa [h'] using Nat.succ_le_of_lt hcap
        · simpa [h', cap, Function.update_of_ne hba] using hh b
      · intro v
        have hch := N.change_arc h a (g a + 1) v
        rw [hb v, hbal v, hzero] at hch
        change MaxFlow.balance N.tail N.head h' v - _ = _ at hch
        split_ifs at hch <;> omega
    have hx := hmax h' hc
    simp [h'] at hx
  · refine ⟨S, hs, ht, ?_⟩
    have hce : MaxFlow.cut N.tail N.head cap S = MaxFlow.cut N.tail N.head N.cap S := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hba : b = a
      · subst b; simp [ht]
      · simp [cap, Function.update_of_ne hba]
    simp only [hbal, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hs,
      ite_eq_right ht, sub_zero, hce] at he
    exact (Int.ofNat_inj.mp he).symm

end CostNetwork

namespace Coupling

variable {E V W A B : Type*} [Fintype E] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]

/-- Strict order preservation suffices for the perturbed unit-profit
optimum to maximize the number of chosen labels. -/
theorem cardinality_cut (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)
    {M N D : ℕ} (hN : Fintype.card E ≤ N) (ξ : E → Fin D) (g : Arc E A B → ℕ)
    (hg : (network L R M (perturb (fun _ => 1) N ξ)).Minimizes g)
    (hcap : (selected g).card < M) :
    let P := network L R M (perturb (fun _ => 1) N ξ)
    ∃ S : Finset (V ⊕ W), .inl L.sink ∈ S ∧ .inr R.sink ∉ S ∧
      MaxFlow.cut P.tail P.head P.cap S = (selected g).card := by
  let w := perturb (fun _ => 1) N ξ
  let P := network L R M w
  have hback := back_eq_card L R M w g hg.1
  have hm : g back < P.cap back := hback.trans_lt hcap
  have hall (f : Arc E A B → ℕ) (hf : P.Circulation f) : f back ≤ g back := by
    rw [hback, back_eq_card L R M w f hf]
    have hv := hg.2 f hf
    change P.value g ≤ P.value f at hv
    unfold P at hv
    rw [value_eq L R M w g (fun e => hg.1.1 (label e)),
      value_eq L R M w f (fun e => hf.1 (label e)), neg_le_neg_iff] at hv
    have ho := optimal_of_perturb (fun _ => 1) hN ξ hv
    simpa using ho
  obtain ⟨S, hs, ht, hc⟩ := P.return_cut g back hg.1 hm hall
  exact ⟨S, hs, ht, hc.trans hback⟩

end Coupling

end GraphicMI
