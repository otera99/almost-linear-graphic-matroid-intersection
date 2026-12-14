module

public import GraphicMI.PriceSplit
public import GraphicMI.Coupling
public import GraphicMI.PotentialRecovery
public import GraphicMI.Perturbation
import Mathlib.Algebra.Order.Ring.Int

/-!
# Prices extracted from the final coupled circulation

We keep the two terminals distinct, with one spare unit on the return
arc, and subtract each terminal's potential on its own side. Positive
flow on the return arc forces equality of their potentials. At zero
flow the remaining inequality suffices for all unselected labels.
-/

@[expose] public section

namespace GraphicMI

variable {V W A B E : Type*}

namespace RoutingNetwork

variable [Fintype A] [Fintype V] [DecidableEq V]
  {L : RoutingNetwork E V A} {F : Finset E} {g : A → ℕ}

theorem Routes.telescope (h : L.Routes F g) (p : V → ℤ) :
    (∑ a, (p (L.tail a) - p (L.head a)) * g a) =
      ∑ e ∈ F, (p (L.input e) - p L.sink) := by
  calc
    _ = ∑ v, p v * MaxFlow.balance L.tail L.head g v := by
      simp only [MaxFlow.balance, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := V))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [mul_sub, mul_ite, Finset.sum_sub_distrib, sub_mul]
    _ = _ := by
      simp only [h.2, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp only [← Finset.sum_boole, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp [mul_ite]
      · simp [mul_ite, mul_comm]

theorem Routes.price_max (h : L.Routes F g) (p : V → ℤ)
    (hp : ∀ a t, t ≤ L.cap a →
      (p (L.head a) - p (L.tail a)) * g a ≤ (p (L.head a) - p (L.tail a)) * t)
    (J : Finset E) (hJ : L.Routable J) :
    (∑ e ∈ J, (p (L.input e) - p L.sink)) ≤ ∑ e ∈ F, (p (L.input e) - p L.sink) := by
  obtain ⟨f, hf⟩ := hJ
  rw [← h.telescope p, ← hf.telescope p]
  apply Finset.sum_le_sum
  intro a _
  have := hp a _ (hf.1 a)
  rw [← neg_sub (p (L.tail a)), neg_mul, neg_mul, neg_le_neg_iff] at this
  exact this

end RoutingNetwork

namespace Coupling

variable [Fintype E] [Fintype V] [Fintype W] [Fintype A] [Fintype B]
  [DecidableEq V] [DecidableEq W] (L : RoutingNetwork E V A) (R : RoutingNetwork E W B)
  {M N r : ℕ} (a : E → ℤ) (g : Arc E A B → ℕ)

omit [Fintype W] in
/-- Restoring the original label costs and enlarging the return capacity
preserves optimality, even on trials on which isolation fails. -/
theorem restore_min (hM : Fintype.card E ≤ M) (hN : Fintype.card E ≤ N)
    (ξ : E → Fin r) (h : (network L R M (perturb a N ξ)).Minimizes g) :
    (network L R (M + 1) a).Minimizes g := by
  have hg : (network L R (M + 1) a).Circulation g := by
    refine ⟨?_, h.1.2⟩
    rintro (i | j | e | u)
    · exact h.1.1 (.inl i)
    · exact h.1.1 (.inr (.inl j))
    · exact h.1.1 (label e)
    · exact (show g (.inr (.inr (.inr u))) ≤ M from h.1.1 _).trans (Nat.le_succ _)
  refine ⟨hg, ?_⟩
  intro f hf
  obtain ⟨hl, hr, hval⟩ := decode L R _ _ f hf
  have hb := (optimal L R _ _ hM g h).2.2 _ ⟨_, hl⟩ ⟨_, hr⟩
  rw [hval, (decode L R _ _ g hg).2.2, neg_le_neg_iff]
  exact optimal_of_perturb a hN ξ hb

def leftPrice (π : V ⊕ W → ℤ) (e : E) :=
  π (.inl (L.input e)) - π (.inl L.sink)

def rightPrice (π : V ⊕ W → ℤ) (e : E) :=
  -π (.inr (R.input e)) - -π (.inr R.sink)

theorem prices_of_potential {P Q : Finset E → Prop} (hM : Fintype.card E < M)
    (hg : (network L R M a).Circulation g)
    (π : V ⊕ W → ℤ) (hπ : ((network L R M a).residual g).Potential π)
    (hp : P (selected g)) (hq : Q (selected g))
    (monoP : ∀ ⦃J K⦄, J ⊆ K → P K → P J) (monoQ : ∀ ⦃J K⦄, J ⊆ K → Q K → Q J)
    (routeP : ∀ J, P J → L.Routable J) (routeQ : ∀ J, Q J → R.Routable J) :
    PriceSplit P Q a (selected g) (PriceSplit.first a (leftPrice L π))
      (PriceSplit.second a (leftPrice L π)) := by
  obtain ⟨hl, hr, _⟩ := decode L R M a g hg
  let D := network L R M a
  obtain ⟨hplus, hminus⟩ := (D.potential_iff g π).mp hπ
  have hb := back_eq_card L R M a g hg
  have hlt : g back < M := hb.trans_lt ((selected g).card_le_univ.trans_lt hM)
  have hb' : 0 ≤ (0 : ℤ) + π (.inr R.sink) - π (.inl L.sink) := hplus back hlt
  refine PriceSplit.of_dual (v := rightPrice R π) hp hq monoP monoQ ?_ ?_ ?_ ?_
  · intro J hJ
    apply hl.price_max (fun x => π (.inl x)) _ J (routeP J hJ)
    intro i t ht
    simpa only [CostNetwork.reduced, D, network, Sum.elim_inl, zero_add, left] using
      D.reduced_min g hπ (.inl i) t ht
  · intro J hJ
    apply hr.price_max (fun y => -π (.inr y)) _ J (routeQ J hJ)
    intro j t ht
    simpa only [CostNetwork.reduced, D, network, Sum.elim_inl, Sum.elim_inr,
      zero_add, right, neg_sub_neg] using D.reduced_min g hπ (.inr (.inl j)) t ht
  · intro e he
    have hpos : 0 < g back := hb.symm ▸ Finset.card_pos.mpr ⟨e, he⟩
    have h1 : (0 : ℤ) + π (.inr R.sink) - π (.inl L.sink) ≤ 0 := hminus back hpos
    have h2 : -a e + π (.inl (L.input e)) - π (.inr (R.input e)) ≤ 0 :=
      hminus (label e) (by rw [mem_selected.mp he]; decide)
    unfold leftPrice rightPrice
    omega
  · intro e he
    have hn : g (label e) ≠ 1 := mt mem_selected.mpr he
    have hu : g (label e) ≤ 1 := hg.1 (label e)
    have h2 : 0 ≤ -a e + π (.inl (L.input e)) - π (.inr (R.input e)) :=
      hplus (label e) (Nat.lt_of_le_of_ne hu hn)
    unfold leftPrice rightPrice
    omega

section Extraction

variable (hM : Fintype.card E ≤ M) (hN : Fintype.card E ≤ N) (ξ : E → Fin r)
  (h : (network L R M (perturb a N ξ)).Minimizes g)

/-- The raw left price is read from the restored residual network.
It can be recovered from any minimum-cost augmented transshipment. -/
noncomputable def rawPrice : E → ℤ :=
  let D := network L R (M + 1) a
  leftPrice L ((D.residual g).sourcePrices (D.residual_nonneg g (restore_min L R a g hM hN ξ h)))

theorem rawPrice_eq_of_reads
    {f : (Arc E A B ⊕ Arc E A B) ⊕ (V ⊕ W) → ℕ}
    (hf : ((network L R (M + 1) a).residual g).augmented.Best
      (CostNetwork.supply (V ⊕ W)) f)
    {π : V ⊕ W → ℤ} (hp : ((network L R (M + 1) a).residual g).Reads f π) :
    rawPrice L R a g hM hN ξ h = leftPrice L π := by
  let D := network L R (M + 1) a
  have hn := D.residual_nonneg g (restore_min L R a g hM hN ξ h)
  exact congrArg (leftPrice L)
    ((D.residual g).reads_unique hf.1 ((D.residual g).reads_sourcePrices hn hf) hp)

theorem rawPrice_spec {P Q : Finset E → Prop}
    (hp : P (selected g)) (hq : Q (selected g))
    (monoP : ∀ ⦃J K⦄, J ⊆ K → P K → P J) (monoQ : ∀ ⦃J K⦄, J ⊆ K → Q K → Q J)
    (routeP : ∀ J, P J → L.Routable J) (routeQ : ∀ J, Q J → R.Routable J) :
    PriceSplit P Q a (selected g) (PriceSplit.first a (rawPrice L R a g hM hN ξ h))
      (PriceSplit.second a (rawPrice L R a g hM hN ξ h)) := by
  have hm := restore_min L R a g hM hN ξ h
  exact prices_of_potential L R a g (Nat.lt_succ_of_le hM) hm.1 _
    (((network L R (M + 1) a).residual g).sourcePrices_spec
      ((network L R (M + 1) a).residual_nonneg g hm))
    hp hq monoP monoQ routeP routeQ

end Extraction

end Coupling

end GraphicMI
