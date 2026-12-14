module

public import GraphicMI.PairBlocks
public import GraphicMI.Ram.ChildStart

/-!
# Exact recursive acceptance using counts and leaf ranks

Only the unit-profit requests have to cover the entire parent set.
Their two selected sets are disjoint and contained in the request,
so two counts suffice. Both recursive answers are always evaluated.
-/

@[expose] public section
namespace GraphicMI.Ram.Child
open LGraph

def status {α : Type*} (A : Option α) : ℕ := A.isSome.toNat

theorem status_le {α : Type*} (A : Option α) : status A ≤ 1 := by cases A <;> simp [status]

theorem status_zero {α : Type*} {A : Option α} : status A = 0 ↔ A = none := by
  cases A <;> simp [status]

def leafResult (k c r : ℕ) : ℕ := if k=1 ∧ r=c then 1 else 0

def verdict (mode n c d a b : ℕ) : ℕ :=
  if mode=0 ∨ c+d=n then a*b else 0

variable {V W E Ω : Type*} [DecidableEq E] {G : LGraph V E} {H : LGraph W E}
  {S : Finset E} {k l M K A : ℕ} {a : E → ℤ}

omit [DecidableEq E] in
theorem rank_full : G.rank S = S.card ↔ G.Forest S := by
  refine ⟨fun h => ?_,G.rank_forest⟩
  by_contra hbad
  have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by
    intro he; subst S; exact hbad (fun _ hx => by simp at hx)))
  have hlt : G.rank S ≤ S.card - 1 := G.rank_le fun I hi hf => by
    have ne : I ≠ S := by intro he; exact hbad (he ▸ hf)
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hi,ne⟩)
    omega
  omega

omit [DecidableEq E] in
theorem atLeaf_status :
    status (SplitOracle.atLeaf G k S) = leafResult k S.card (G.rank S) := by
  classical
  unfold SplitOracle.atLeaf leafResult
  split
  next h => rw [ite_eq_left ⟨h.1,rank_full.mpr h.2⟩]; rfl
  next h => rw [ite_eq_right (fun p => h ⟨p.1,rank_full.mp p.2⟩)]; rfl

variable (Z : G.SplitAnswer S k a) (L : Option (G.Blocks (k/2) Z.left))
  (R : Option (G.Blocks (k-k/2) Z.right))

theorem covered : Z.left ∪ Z.right = S ↔ Z.left.card + Z.right.card = S.card := by
  rw [← Finset.card_union_of_disjoint Z.disjoint]
  exact ⟨congrArg Finset.card,fun h => Finset.eq_of_subset_of_card_le Z.inside h.ge⟩

theorem assemble_status : status (SplitOracle.assemble Z L R) =
    verdict 1 S.card Z.left.card Z.right.card (status L) (status R) := by
  unfold SplitOracle.assemble verdict
  split
  next h =>
    rw [ite_eq_left (.inr ((covered Z).mp h))]
    cases L <;> cases R <;> rfl
  next h =>
    rw [ite_eq_right (by simp [←covered Z,h])]
    rfl

theorem join_status : status (Z.join L R) =
    verdict 0 S.card Z.left.card Z.right.card (status L) (status R) := by
  cases L <;> cases R <;> rfl

variable [Fintype Ω] (Q : G.SplitOracle Ω K M A)

noncomputable def check : (n : ℕ) → Finset E → ℕ → (Fin n → Ω) → ℕ
  | 0,S,k,_ => leafResult k S.card (G.rank S)
  | n+1,S,k,τ =>
    if h : 2 ≤ k ∧ k ≤ K then
      let Y := Q.call S k h.1 h.2 (fun _ => 1) (τ 0)
      verdict 1 S.card Y.left.card Y.right.card
        (check n Y.left (k/2) (Fin.tail τ))
        (check n Y.right (k-k/2) (Fin.tail τ))
    else leafResult k S.card (G.rank S)

theorem check_eq {n : ℕ} (τ : Fin n → Ω) :
    check Q n S k τ = status (Q.descend n S k τ) := by
  induction n generalizing S k with
  | zero => exact atLeaf_status.symm
  | succ n ih =>
    rw [check,SplitOracle.descend]
    split
    · simp only [ih,assemble_status]
    · exact atLeaf_status.symm

variable [Fintype E]

theorem root_status (hk : 2 ≤ k) (hK : k ≤ K) (a : E → ℤ) (n : ℕ) (τ : Fin (n+1) → Ω) :
    let Y := Q.call Finset.univ k hk hK a (τ 0)
    status (Q.root hk hK a n τ) =
      verdict 0 (Fintype.card E) Y.left.card Y.right.card
        (check Q n Y.left (k/2) (Fin.tail τ))
        (check Q n Y.right (k-k/2) (Fin.tail τ)) := by
  simp only [check_eq,SplitOracle.root,status,Option.isSome_map]
  exact join_status _ _ _

theorem pair_status {N b : ℕ}
    (plan : ∀ w, ScaledPlan (ScaledModel.pair G H k l) (ScaledState G H)
      w (scaledStep N) (scaledAlphabet k l N))
    (P : G.SplitOracle (RandomLayer E N (b+1) A) N (N^(b+1)) A)
    (D : H.SplitOracle (RandomLayer E N (b+1) A) N (N^(b+1)) A)
    (a : E → ℤ) (τ : PairInput E k l N b A) :
    let I := ScaledPlan.run plan a (b+1) A τ.1
    status (G.verifyPair H plan P D a τ) =
      verdict 0 (Fintype.card E) I.card I.card
        (check P (Nat.clog 2 N) I k τ.2) (check D (Nat.clog 2 N) I l τ.2) := by
  simp only [check_eq,verifyPair]
  generalize ScaledPlan.run plan a (b+1) A τ.1 = I
  cases P.descend (Nat.clog 2 N) I k τ.2 <;>
    cases D.descend (Nat.clog 2 N) I l τ.2 <;> rfl

end GraphicMI.Ram.Child
