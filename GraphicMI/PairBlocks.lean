module

public import GraphicMI.PackingTrial
public import GraphicMI.ScaledPair

/-!
# Corollary 4 with both partitions

The paired solver produces a single candidate set. Verification invokes
the unit-profit recursive routines on that set, using the two different
graphs. An invalid partition cannot be returned.
-/

@[expose] public section
namespace GraphicMI.LGraph

variable {V W E : Type*} {G : LGraph V E} {H : LGraph W E} {k l N b A : ℕ}

structure DoublePacking (G : LGraph V E) (H : LGraph W E) (k l : ℕ) where
  labels : Finset E
  left : G.Blocks k labels
  right : H.Blocks l labels

namespace DoublePacking

def combine (I : Finset E) (L : Option (G.Blocks k I)) (R : Option (H.Blocks l I)) :
    Option (G.DoublePacking H k l) :=
  L.bind fun x => R.map fun y => ⟨I,x,y⟩

theorem combine_none (I : Finset E) (L : Option (G.Blocks k I)) (R : Option (H.Blocks l I)) :
    combine I L R = none ↔ L = none ∨ R = none := by
  cases L <;> cases R <;> simp [combine]

theorem labels_eq (I : Finset E) {L : Option (G.Blocks k I)} {R : Option (H.Blocks l I)}
    {B : G.DoublePacking H k l} (h : combine I L R = some B) : B.labels = I := by
  cases L <;> cases R <;> simp [combine] at h
  subst B
  rfl

def Optimal [DecidableEq E] (a : E → ℤ) (B : G.DoublePacking H k l) : Prop :=
  G.CommonPackingOptimum H k l a B.labels

end DoublePacking

abbrev PairInput (E : Type*) (k l N b A : ℕ) :=
  ScaledInput E (scaledAlphabet k l N) N (b+1) A ×
    (Fin (Nat.clog 2 N) → RandomLayer E N (b+1) A)

variable [Fintype E] [DecidableEq E]
  (G : LGraph V E) (H : LGraph W E)
  (hg : G.Loopless) (hh : H.Loopless) (hn : Fintype.card (E ⊕ E) ≤ N)
  (hk : 0 < k) (hl : 0 < l)

section Joint

variable (plan : ∀ w, ScaledPlan (ScaledModel.pair G H k l) (ScaledState G H)
    w (scaledStep N) (scaledAlphabet k l N))
  (L : G.SplitOracle (RandomLayer E N (b+1) A) N (N^(b+1)) A)
  (R : H.SplitOracle (RandomLayer E N (b+1) A) N (N^(b+1)) A)
  (a : E → ℤ)

noncomputable def verifyPair (τ : PairInput E k l N b A) :
    Option (G.DoublePacking H k l) :=
  let I := ScaledPlan.run plan a (b+1) A τ.1
  DoublePacking.combine I (L.descend (Nat.clog 2 N) I k τ.2)
    (R.descend (Nat.clog 2 N) I l τ.2)

theorem verifyPair_exact (hN : Fintype.card E ≤ N) (τ : PairInput E k l N b A)
    {B : G.DoublePacking H k l} (h : G.verifyPair H plan L R a τ = some B) :
    B.Optimal a := by
  have he : B.labels = ScaledPlan.run plan a (b+1) A τ.1 :=
    DoublePacking.labels_eq _ h
  refine ⟨B.left.packing,B.right.packing,?_⟩
  rw [he]
  exact ScaledPlan.dominates plan a hN τ.1

include hk hl in
theorem verifyPair_risk (hN : Fintype.card E ≤ N) (hkl : k + l ≤ N)
    (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Risk (N ^ (b+1)) (1 + (k-1 + (l-1)))
      (fun τ => G.verifyPair H plan L R a τ = none) := by
  classical
  have hpos : 0 < N := by omega
  let F := ScaledPlan.run plan a (b+1) A
  have h : Risk (N ^ (b+1)) 1 (fun ω => ¬ (G.Packing k (F ω) ∧ H.Packing l (F ω))) := by
    let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
    apply Risk.iff_count.mpr
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (ScaledPlan.rejections plan a hN hpos ha (b+1))
    congr 2
    apply Finset.filter_congr
    intro τ _
    unfold ScaledPlan.attempt
    split
    · rename_i h
      exact iff_of_false (not_not_intro h) (by simp)
    · rename_i h
      exact iff_of_true h rfl
  apply Risk.bind h (F := fun x y => G.verifyPair H plan L R a (x,y) = none)
  intro x hx
  have hp := not_not.mp hx
  have hleft := L.descend_risk hA hk
    (by omega) ((show k ≤ N by omega).trans (Nat.le_pow_clog (by decide : 1 < 2) N)) hp.1
  have hright := R.descend_risk hA hl
    (by omega) ((show l ≤ N by omega).trans (Nat.le_pow_clog (by decide : 1 < 2) N)) hp.2
  exact (hleft.add hright).mono fun y hy => (DoublePacking.combine_none (F x) _ _).mp hy

include hk hl in
theorem verifyPair_guarantee [NeZero k] [NeZero l] (hN : Fintype.card E ≤ N)
    (hkl : k + l ≤ N) (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.verifyPair H plan L R a) (DoublePacking.Optimal a) (N ^ b) := by
  have hsize : 2 ≤ N := by omega
  refine Restart.guarantee _ _ (hsize.trans (Nat.le_pow hb))
    (fun τ _ h => G.verifyPair_exact H plan L R a hN τ h) ?_
  have h := Risk.iff_count.mp (G.verifyPair_risk H hk hl plan L R a hN hkl hA ha)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < N)
  rw [Nat.mul_assoc, ← pow_succ]
  refine h.trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

end Joint

section Loopless

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (hNpos : 0 < N) {a : E → ℤ}

noncomputable def pairAttempt (a : E → ℤ) (b A : ℕ) :=
  G.verifyPair H (G.pairPlan H hg hh (by rw [Fintype.card_sum] at hn; omega : Fintype.card E ≤ N) hk hl)
    (G.splitter hg hn hNpos (b+1) A) (H.splitter hh hn hNpos (b+1) A) a

theorem pairAttempt_exact (τ : PairInput E k l N b A) {B : G.DoublePacking H k l}
    (h : G.pairAttempt H hg hh hn hk hl hNpos a b A τ = some B) : B.Optimal a :=
  G.verifyPair_exact H _ _ _ a (by rw [Fintype.card_sum] at hn; omega) τ h

theorem pairAttempt_risk (hkl : k + l ≤ N) (b : ℕ) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Risk (N ^ (b+1)) (1 + (k-1 + (l-1)))
      (fun τ => G.pairAttempt H hg hh hn hk hl hNpos a b A τ = none) :=
  G.verifyPair_risk H hk hl _ _ _ a (by rw [Fintype.card_sum] at hn; omega) hkl hA ha

theorem pairAttempt_guarantee [NeZero k] [NeZero l]
    (hkl : k + l ≤ N) (hb : 0 < b) (hA : 1 ≤ A) (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (G.pairAttempt H hg hh hn hk hl hNpos a b A)
      (DoublePacking.Optimal a) (N ^ b) :=
  G.verifyPair_guarantee H hk hl _ _ _ a (by rw [Fintype.card_sum] at hn; omega) hkl hb hA ha

end Loopless

end GraphicMI.LGraph
