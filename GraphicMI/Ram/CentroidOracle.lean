module

public import GraphicMI.Ram.CentroidSlice

/-!
# Algorithm 3 using compact source programs and explicit table orders

Reindex the perturbations by the same order as the endpoint arrays.
The alphabet for the two updates depends only on the budget, so its
sample needs no reindexing.
-/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots

open LGraph WordRAM

variable {V E : Type*} {G : LGraph V E} {S : Finset E} {N d k b A : ℕ}
  {name : V → ℕ} {u : Fin S.card ≃ ↥S}

abbrev DenseTape (m k N b A : ℕ) :=
  ScaledInput (Fin m ⊕ Fin m) (scaledAlphabet (k/2) (k-k/2) N) N b A

def reindex (u : Fin S.card ≃ ↥S) : RequestTape S k N b A ≃ DenseTape S.card k N b A :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.sumCongr u.symm u.symm) (Equiv.refl _)) (Equiv.refl _)

variable [DecidableEq E]

namespace Slice

variable (D : Slice G S N d name u) (p : Program) (c : ℕ)

noncomputable def request (hk : 2 ≤ k) (a : E → ℤ) (τ : RequestTape S k N b A) :
    G.SplitAnswer S k a := by
  have hs := D.source.split_correct p c (by omega : 0 < k/2) (by omega : 0 < k-k/2) D.size
    (a ∘ labels u) (reindex u τ)
  exact D.answer a _ hs.1 hs.2

theorem request_failures (hk : 2 ≤ k) (hN : 0 < N) (a : E → ℤ) (ha : ∀ e, a e ≤ (A : ℤ))
    (b : ℕ) : Risk (N^b) 1 (fun τ : RequestTape S k N b A => ¬ (D.request p c hk a τ).Legal) := by
  classical
  have hl : 0 < k/2 := by omega
  have hr : 0 < k-k/2 := by omega
  let L := D.source.splitRun p c hl hr D.size (a ∘ labels u) b A
  have hf : Risk (N^b) 1 (fun τ => ¬ ScaledSplit.Legal D.graph (k/2) (k-k/2) (L τ)) := by
    apply Risk.iff_count.mpr
    rw [one_mul]
    exact D.source.split_failures p c hl hr D.size hN (a ∘ labels u) (fun e => ha _) b
  refine (Risk.pull (reindex u) hf).mono ?_
  intro τ hbad hgood
  exact hbad ⟨(D.present.packing _ _).mp hgood.2.1,(D.present.packing _ _).mp hgood.2.2⟩

end Slice

/-- The edge order may be chosen separately on each restriction. The
family records the output of the same program on each such input. -/
abbrev Family (G : LGraph V E) (N d : ℕ) (name : V → ℕ)
    (order : ∀ S : Finset E, Fin S.card ≃ ↥S) := ∀ S, Slice G S N d name (order S)

namespace Family

variable [Fintype E] {order : ∀ S : Finset E, Fin S.card ≃ ↥S}

omit [DecidableEq E] in
theorem exists_of_names (order : ∀ S : Finset E, Fin S.card ≃ ↥S)
    (hg : G.Loopless) (hm : Fintype.card (E ⊕ E) ≤ N)
    (hf : ∀ S, Compact.Faithful G (labels (order S)) name)
    (hkey : ∀ S i, Compact.values G (labels (order S)) name i ≤ (N+2)^d) :
    Nonempty (Family G N d name order) := by
  classical
  refine ⟨fun S => Classical.choice (Slice.exists_of_names (order S) (fun i _ => hg i) ?_
    (hf S) (hkey S))⟩
  rw [Fintype.card_sum] at hm
  exact (Nat.add_le_add (Finset.card_le_univ S) (Finset.card_le_univ S)).trans hm

variable (F : Family G N d name order) (p : Program) (c : ℕ)

noncomputable def oracle (hN : 0 < N) (b A : ℕ) :
    G.SplitOracle (RandomLayer E N b A) N (N^b) A where
  call S _ hl hk a ω := (F S).request p c hl a (ω (index S hl hk))
  failures S k hl hk a ha := by
    let T (i : RequestIndex E N) := RequestTape i.1 i.2.val.val N b A
    exact Risk.project (Equiv.piSplitAt (index S hl hk) T)
      ((F S).request_failures p c hl hN a ha b)

noncomputable def attempt (hl : 2 ≤ k) (hk : k ≤ N) (a : E → ℤ) (b A : ℕ) :
    PackingTape E k N b A → Option (G.Packed k) :=
  (F.oracle p c (by omega) (b+1) A).attempt hl hk a

theorem guarantee (hl : 2 ≤ k) (hk : k ≤ N) (hb : 0 < b)
    (hA : 1 ≤ A) {a : E → ℤ} (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (F.attempt p c hl hk a b A) (Packed.Optimal a) (N^b) :=
  (F.oracle p c (by omega) (b+1) A).guarantee hl hk (by omega) hb hk rfl hA ha

end Family

end GraphicMI.Ram.CentroidRoots
