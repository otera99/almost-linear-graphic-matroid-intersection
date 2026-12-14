module

public import GraphicMI.CentroidPolicy

/-!
# Both scaled optimizers with caller-supplied table and Euler permutations

The two kinds of numberings need not coincide. In each case, the
solver's actual minimizing flow supplies both the candidate and the
two route updates. The cost of table generation is separate.
-/

@[expose] public section

namespace GraphicMI.Ram

open LGraph WordRAM

universe v w e

set_option synthInstance.maxSize 8192

variable {V : Type v} {W : Type w} {E : Type e} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]
  {G : LGraph V E} {H : LGraph W E} {N b A d D j k l : ℕ} {δ : ℝ}

structure PairIndexed (s : ScaledState G H) (N : ℕ) where
  L : IndexedScene G s.1.val N
  R : IndexedScene H s.2.val N
  order : PairOrder L.toScene R.toScene

namespace PairIndexed

variable {s : ScaledState G H} (Z : PairIndexed s N) (p : Program) (c : ℕ)

def tables : PairTables G H s.1.val s.2.val N := ⟨Z.L.toScene,Z.R.toScene,Z.order⟩

noncomputable def turn (hN : Fintype.card E ≤ N) (k l : ℕ) (w : E → ℤ) :
    IndexedTurn (ScaledModel.pair G H k l) w N s :=
  IndexedTurn.pair (s := s) Z.L Z.R hN w
    (Z.order.dispatch (Z.tables.net k l w) p c N).optimal

abbrev Build (G : LGraph V E) (H : LGraph W E) (N : ℕ) :=
  (E → ℤ) → ∀ s : ScaledState G H, PairIndexed s N

variable (build : Build G H N) (hN : Fintype.card E ≤ N) (hk : 0 < k) (hl : 0 < l)

noncomputable def plan (w : E → ℤ) :
    ScaledPlan (ScaledModel.pair G H k l) (ScaledState G H) w (scaledStep N)
      (scaledAlphabet k l N) :=
  IndexedTurn.plan hk hl (fun s => ⟨s.1.property.1,s.2.property.1⟩)
    (fun a s => (build a s).turn p c hN k l a) w

theorem guarantee [NeZero k] [NeZero l] (hn : 2 ≤ N) (hb : 0 < b)
    {a : E → ℤ} (ha : ∀ e, a e ≤ (A : ℤ)) :
    Restart.Guarantee (ScaledPlan.attempt (plan p c build hN hk hl) a b A)
      (fun I => G.Packing k I ∧ H.Packing l I ∧ ∀ J,
        G.Packing k J ∧ H.Packing l J → (∑ e ∈ J, a e) ≤ ∑ e ∈ I, a e) (N ^ b) := by
  apply Restart.guarantee _ _ (hn.trans (Nat.le_pow hb))
  · intro τ I hi
    obtain ⟨⟨hG,hH⟩,ho⟩ := ScaledPlan.exact _ _ hN τ hi
    exact ⟨hG,hH,ho⟩
  · exact ScaledPlan.rejections _ _ hN (by omega) ha b

def Calls (D j : ℕ) (δ : ℝ) (a : E → ℤ)
    (τ : ScaledInput E (scaledAlphabet k l N) N b A) :=
  let w := perturb a N τ.1
  let P := plan p c build hN hk hl w
  Transcript N (Fintype.card E) (scaledRounds N b A) j δ fun i t =>
    let Z := build w (P.state τ.2 i.val)
    Z.order.Delivered (Z.tables.net k l w) p c D N t

theorem calls (h : Budget.{max v w e,max v w e} p c D N b d j δ)
    (hu : k ≤ N) (hv : l ≤ N) (hA : A ≤ N ^ d)
    (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)
    (τ : ScaledInput E (scaledAlphabet k l N) N b A) :
    Calls p c build hN hk hl D j δ a τ := by
  let w := perturb a N τ.1
  let P := plan p c build hN hk hl w
  unfold Calls
  dsimp only
  refine transcript ?_
  intro i
  let Z := build w (P.state τ.2 i.val)
  have hf := pair_conforms Z.L.toScene Z.R.toScene Z.order h.1 hN hu hv hA a ha τ.1
  have ht := h.2 A hA _ (le_max_right _ _) Z.order (Z.tables.net k l w) _ hf
  exact ⟨(Z.order.dispatch (Z.tables.net k l w) p c N).time,ht.1,ht.2⟩

end PairIndexed

structure SplitIndexed (s : ScaledState G G) (N : ℕ) where
  L : IndexedScene G s.1.val N
  R : IndexedScene G s.2.val N
  order : SplitOrder L.toScene R.toScene

namespace SplitIndexed

variable {s : ScaledState G G} (Z : SplitIndexed s N) (p : Program) (c : ℕ)

noncomputable def net (k l : ℕ) (a : E ⊕ E → ℤ) :=
  ScaledSplit.network (Z.L.shape.gates.network k N) (Z.R.shape.gates.network l N) N a

noncomputable def turn (hN : Fintype.card (E ⊕ E) ≤ N) (k l : ℕ) (w : E ⊕ E → ℤ) :
    IndexedTurn (ScaledModel.split G k l) w N s :=
  IndexedTurn.split (s := s) Z.L Z.R hN w (Z.order.dispatch (Z.net k l w) p c N).optimal

abbrev Build (G : LGraph V E) (N : ℕ) :=
  (E ⊕ E → ℤ) → ∀ s : ScaledState G G, SplitIndexed s N

variable (build : Build G N) (hN : Fintype.card (E ⊕ E) ≤ N) (hk : 0 < k) (hl : 0 < l)

noncomputable def plan (w : E ⊕ E → ℤ) :
    ScaledPlan (ScaledModel.split G k l) (ScaledState G G) w (scaledStep N)
      (scaledAlphabet k l N) :=
  IndexedTurn.plan hk hl (fun s => ⟨s.1.property.1,s.2.property.1⟩)
    (fun a s => (build a s).turn p c hN k l a) w

noncomputable def run (a : E → ℤ) (b A : ℕ)
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :=
  ScaledPlan.run (plan p c build hN hk hl) (Sum.elim a a) b A τ

theorem correct (a : E → ℤ) (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :
    let Z := run p c build hN hk hl a b A τ
    Disjoint Z.toLeft Z.toRight ∧
      ∀ I, G.Packing (k+l) I → (∑ e ∈ I, a e) ≤ ∑ e ∈ Z.toLeft ∪ Z.toRight, a e := by
  let P := plan p c build hN hk hl
  have hd := ScaledPlan.valid P (Sum.elim a a) τ
  refine ⟨hd,?_⟩
  intro I hI
  obtain ⟨J,hJ,rfl⟩ := ScaledSplit.packing_iff_legal.mp hI
  have hu := ScaledPlan.dominates P (Sum.elim a a) hN τ J hJ
  rw [ScaledSplit.profit a hJ.1,ScaledSplit.profit a hd] at hu
  exact hu

open Classical in
theorem failures (hn : 0 < N) (a : E → ℤ) (ha : ∀ e, a e ≤ (A : ℤ)) (b : ℕ) :
    (Finset.univ.filter fun τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A =>
      ¬ ScaledSplit.Legal G k l (run p c build hN hk hl a b A τ)).card * N ^ b ≤
      Fintype.card (ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) := by
  let _ : NeZero (scaledAlphabet k l N) := ⟨(scaledAlphabet_pos hk hl N).ne'⟩
  have hp := ScaledPlan.rejections (plan p c build hN hk hl) (Sum.elim a a) hN hn
    (A := A) (by rintro (e | e) <;> exact ha e) b
  refine le_trans (le_of_eq ?_) hp
  congr 2
  apply Finset.filter_congr
  intro τ _
  unfold ScaledPlan.attempt
  split
  · rename_i h
    exact iff_of_false (not_not_intro h) (by simp)
  · rename_i h
    exact iff_of_true h rfl

def Calls (D j : ℕ) (δ : ℝ) (a : E → ℤ)
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :=
  let w := perturb (Sum.elim a a) N τ.1
  let P := plan p c build hN hk hl w
  Transcript N (Fintype.card E) (scaledRounds N b A) j δ fun i t =>
    let Z := build w (P.state τ.2 i.val)
    Z.order.Delivered (Z.net k l w) p c D N t

theorem calls (h : Budget.{max v e,max v e} p c D N b d j δ)
    (hu : k ≤ N) (hv : l ≤ N) (hA : A ≤ N ^ d)
    (a : E → ℤ) (ha : ∀ e, (a e).natAbs ≤ A)
    (τ : ScaledInput (E ⊕ E) (scaledAlphabet k l N) N b A) :
    Calls p c build hN hk hl D j δ a τ := by
  let w := perturb (Sum.elim a a) N τ.1
  let P := plan p c build hN hk hl w
  unfold Calls
  dsimp only
  refine transcript ?_
  intro i
  let Z := build w (P.state τ.2 i.val)
  have he : Fintype.card E ≤ N := by rw [Fintype.card_sum] at hN; omega
  have hf := split_conforms Z.L.toScene Z.R.toScene Z.order h.1 he hu hv hA (Sum.elim a a)
    (by rintro (e | e) <;> exact ha e) τ.1
  have ht := h.2 A hA _ (le_max_right _ _) Z.order (Z.net k l w) _ hf
  exact ⟨(Z.order.dispatch (Z.net k l w) p c N).time,ht.1,ht.2⟩

end SplitIndexed

end GraphicMI.Ram
