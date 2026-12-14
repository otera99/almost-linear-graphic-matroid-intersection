module

public import GraphicMI.PackingTrial
public import GraphicMI.Intersection

/-! Theorem 3 for integer profits, including loops and the one-forest case.
Tapes for the unused branch are ignored. -/

@[expose] public section
namespace GraphicMI.LGraph

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  (G : LGraph V E) {N b A k : ℕ}

abbrev PackInput (k N b A : ℕ) :=
  AlgorithmTape E N b A × PackingTape (G.Live G) k N b A

open Classical in
noncomputable def asOne (I : Finset E) : G.Packed 1 :=
  if h : G.Forest I then ⟨I,Blocks.leaf h⟩ else ⟨∅,Blocks.empty G 1⟩

def mapPacked (B : (G.restrict (G.embed G)).Packed k) : G.Packed k :=
  ⟨B.labels.map (G.embed G), B.blocks.map (G.embed G)⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem mapPacked_optimal {a : E → ℤ} (B : (G.restrict (G.embed G)).Packed k)
    (h : B.Optimal (G.liveProfit G a)) : (G.mapPacked B).Optimal a := by
  have hp := B.blocks.packing
  have ho := (G.commonPackingOptimum_live G k k a B.labels).mp
    ⟨hp,hp,fun I hi => h I hi.1⟩
  exact fun I hi => ho.2.2 I ⟨hi,hi⟩

omit [DecidableEq E] [Fintype V] in
theorem live_double (hn : 2 * Fintype.card E ≤ N) :
    Fintype.card (G.Live G ⊕ G.Live G) ≤ N := by
  rw [Fintype.card_sum]
  have := G.live_card G
  omega

noncomputable def packingAttempt (hn : 2 * Fintype.card E ≤ N) (hk : 1 ≤ k) (hkn : k ≤ N)
    (a : E → ℤ) (b A : ℕ) (τ : G.PackInput k N b A) : Option (G.Packed k) :=
  if he : k = 1 then
    (G.intersection G (by omega : Fintype.card E ≤ N) a b A τ.1).map
      (fun I => he.symm ▸ G.asOne I)
  else
    ((G.restrict (G.embed G)).packTrial (G.left_loopless G) (G.live_double hn)
      (by omega : 2 ≤ k) hkn (G.liveProfit G a) b A τ.2).map G.mapPacked

theorem packing_guarantee (hn : 2 * Fintype.card E ≤ N) (hk : 1 ≤ k) (hkn : k ≤ N)
    (hN : 2 ≤ N) {a : E → ℤ} (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.packingAttempt hn hk hkn a b A) (Packed.Optimal a) (N ^ b) := by
  classical
  have hM := hN.trans (Nat.le_pow hb)
  unfold packingAttempt
  by_cases he : k = 1
  · subst k
    have h := G.intersection_guarantee G (by omega : Fintype.card E ≤ N) hN hb ha
    have ok : ∀ I, G.CommonOptimum G a I → (G.asOne I).Optimal a := by
      intro I hi
      rw [asOne,dite_eq_left hi.1]
      exact fun J hj => hi.2.2 _ ⟨packing_one_iff.mp hj,packing_one_iff.mp hj⟩
    have ht := (h.map (valid' := Packed.Optimal a) G.asOne ok).prod
      (Equiv.refl (G.PackInput 1 N b A)) hM
    exact ht
  · have h := (G.restrict (G.embed G)).packTrial_guarantee (G.left_loopless G)
      (G.live_double hn) (by omega : 2 ≤ k) hkn hb hA (G.liveProfit_le G ha)
    have ht := (h.map (valid' := Packed.Optimal a) G.mapPacked G.mapPacked_optimal).prod
      (Equiv.prodComm (AlgorithmTape E N b A) (PackingTape (G.Live G) k N b A)) hM
    simp only [dite_eq_right he]
    exact ht

theorem packing_exact (hn : 2 * Fintype.card E ≤ N) (hk : 1 ≤ k) (hkn : k ≤ N)
    (hN : 2 ≤ N) {a : E → ℤ} (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ))
    (τ : G.PackInput k N b A) {B : G.Packed k}
    (h : G.packingAttempt hn hk hkn a b A τ = some B) : B.Optimal a :=
  (G.packing_guarantee hn hk hkn hN hb hA ha).correct (fun _ => τ) 1 B h

end GraphicMI.LGraph
