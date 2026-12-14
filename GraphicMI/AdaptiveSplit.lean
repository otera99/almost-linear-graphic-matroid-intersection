module

public import GraphicMI.AdaptiveTransfer
public import GraphicMI.SequentialTape
public import GraphicMI.SolverOracle

/-!
# Sampling only the reached split requests

A key contains the layer, the exact edge subset and the budget.
Subtrees share a layer number, so identical requests use the same
cached sample. The complete table occurs only in the comparison law.
-/

@[expose] public section

namespace GraphicMI.LGraph

open Adaptive MeasureTheory WordRAM Restart

set_option synthInstance.maxSize 2048

universe v e
variable {V : Type v} {E : Type e} {d N b A w k : ℕ}

abbrev LayerKey (E : Type e) (N d : ℕ) := Fin d × RequestIndex E N

abbrev Cell (b A : ℕ) (i : LayerKey E N d) :=
  RequestTape i.2.1 i.2.2.val.val N b A

instance cell_nonempty (i : LayerKey E N d) : Nonempty (Cell b A i) :=
  request_nonempty i.2.1 i.2.2.property _ _ _

def layers : Table (Cell (E := E) (N := N) (d := d) b A) ≃ (Fin d → RandomLayer E N b A) where
  toFun τ j i := τ (j,i)
  invFun τ i := τ i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl

def cellSize (i : LayerKey E N d) := i.2.1.card + 1

variable [DecidableEq E]

/-- The enumeration can be the local edge numbering of each requested subproblem. -/
noncomputable def layerSource
    (order : ∀ S : Finset E, Fin (Fintype.card (↥S ⊕ ↥S)) ≃ (↥S ⊕ ↥S))
    (hp : Nat.clog 2 (perturbRange N b) ≤ w)
    (hm : ∀ j, 2 ≤ j → j ≤ N → Nat.clog 2 (scaledAlphabet (j/2) (j-j/2) N) ≤ w) :
    Source (Cell (E := E) (N := N) (d := d) b A) :=
  fun i => scaledSampler (order i.2.1) hp A
    (hm i.2.2.val.val i.2.2.property (Nat.le_of_lt_succ i.2.2.val.isLt))

variable [Fintype E] {G : LGraph V E}

abbrev LayerOracle (G : LGraph V E) (N b A : ℕ) :=
  G.SplitOracle (RandomLayer E N b A) N (N^b) A

/-- Every call consults only its own coordinate of a random layer. -/
structure LocalSplit (Q : G.LayerOracle N b A) where
  ask : ∀ (S : Finset E) {k : ℕ}, 2 ≤ k → k ≤ N → ∀ a : E → ℤ,
    RequestTape S k N b A → G.SplitAnswer S k a
  agrees : ∀ S k h hK a τ, ask S h hK a (τ (index S h hK)) = Q.call S k h hK a τ

namespace LocalSplit

variable {Q : G.LayerOracle N b A} (F : LocalSplit Q)

noncomputable def descend (d : ℕ) : (n : ℕ) → (Fin n → Fin d) → (S : Finset E) → (k : ℕ) →
    Tree (Cell (E := E) (N := N) (d := d) b A) (Option (G.Blocks k S))
  | 0, _, S, k => .ret (SplitOracle.atLeaf G k S)
  | n+1, level, S, k =>
      if h : 2 ≤ k ∧ k ≤ N then
        .ask (level 0,index S h.1 h.2) fun t =>
          let Z := F.ask S h.1 h.2 (fun _ => 1) t
          (descend d n (Fin.tail level) Z.left (k/2)).bind fun l =>
          (descend d n (Fin.tail level) Z.right (k-k/2)).bind fun r =>
            .ret (SplitOracle.assemble Z l r)
      else .ret (SplitOracle.atLeaf G k S)

variable (τ : Table (Cell (E := E) (N := N) (d := d) b A))

theorem descend_eval (n : ℕ) (level : Fin n → Fin d) (S : Finset E) (k : ℕ) :
    (F.descend d n level S k).eval τ = Q.descend n S k (fun i => layers τ (level i)) := by
  induction n generalizing S k with
  | zero => rfl
  | succ n ih =>
    rw [descend, SplitOracle.descend]
    split
    next h =>
      simp only [Tree.eval,Tree.eval_bind,ih]
      have he := F.agrees S k h.1 h.2 (fun _ => 1) (layers τ (level 0))
      simp only [layers,Equiv.coe_fn_mk] at he ⊢
      rw [he]
      rfl
    next => rfl

theorem descend_size (n : ℕ) (level : Fin n → Fin d) (S : Finset E) (k : ℕ) :
    (F.descend d n level S k).weight cellSize τ ≤ n * S.card + (k-1) := by
  induction n generalizing S k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [descend]
    split
    next h =>
      let Z := F.ask S h.1 h.2 (fun _ => 1) (τ (level 0,index S h.1 h.2))
      have hcard := Finset.card_le_card Z.inside
      rw [Finset.card_union_of_disjoint Z.disjoint] at hcard
      have hle := Nat.mul_le_mul_left n hcard
      rw [Nat.mul_add] at hle
      have hl := ih (Fin.tail level) Z.left (k/2)
      have hr := ih (Fin.tail level) Z.right (k-k/2)
      simp only [Tree.weight_ask, Tree.weight_bind, Tree.weight_ret, cellSize,index,Nat.succ_mul]
      simp only [Z,index] at hle hl hr
      omega
    next => exact Nat.zero_le _

variable (hk : 2 ≤ k) (hK : k ≤ N) (a : E → ℤ)

/-- The weighted root with two unit-profit child verifications. -/
noncomputable def root (hk : 2 ≤ k) (hK : k ≤ N) (a : E → ℤ) (n : ℕ) :
    Tree (Cell (E := E) (N := N) (d := n+1) b A) (Option (G.Packed k)) :=
  .ask (0,index Finset.univ hk hK) fun t =>
    let Z := F.ask Finset.univ hk hK a t
    (F.descend (n+1) n Fin.succ Z.left (k/2)).bind fun l =>
    (F.descend (n+1) n Fin.succ Z.right (k-k/2)).bind fun r =>
      .ret ((Z.join l r).map fun B => ⟨Z.left ∪ Z.right,B⟩)

theorem root_eval (n : ℕ) (σ : Table (Cell (E := E) (N := N) (d := n+1) b A)) :
    (F.root hk hK a n).eval σ = Q.root hk hK a n (layers σ) := by
  simp only [root,Tree.eval,Tree.eval_bind,descend_eval,SplitOracle.root]
  have he := F.agrees Finset.univ k hk hK a (layers σ 0)
  simp only [layers,Equiv.coe_fn_mk] at he ⊢
  rw [he]
  rfl

theorem root_size (n : ℕ) (σ : Table (Cell (E := E) (N := N) (d := n+1) b A)) :
    (F.root hk hK a n).weight cellSize σ ≤ (n+1) * Fintype.card E + (k-1) := by
  let Z := F.ask Finset.univ hk hK a (σ (0,index Finset.univ hk hK))
  have hcard := Finset.card_le_card Z.inside
  rw [Finset.card_union_of_disjoint Z.disjoint,Finset.card_univ] at hcard
  have hle := Nat.mul_le_mul_left n hcard
  rw [Nat.mul_add] at hle
  have hl := F.descend_size σ n Fin.succ Z.left (k/2)
  have hr := F.descend_size σ n Fin.succ Z.right (k-k/2)
  simp only [root,Tree.weight_ask,Tree.weight_bind,Tree.weight_ret,cellSize,index,
    Finset.card_univ,Nat.succ_mul]
  simp only [Z,index] at hle hl hr
  omega

theorem root_law (n : ℕ) (P : Source (Cell (E := E) (N := N) (d := n+1) b A))
    (B : Option (G.Packed k) → Prop) :
    coins {ω | B ((F.root hk hK a n).online P [] ω)} =
      uniform (Fin (n+1) → RandomLayer E N b A) {t | B (Q.root hk hK a n t)} := by
  rw [Tree.law]
  simp only [F.root_eval]
  exact uniform_equiv layers (fun t => B (Q.root hk hK a n t))

variable [Fintype V] [DecidableEq V] (G : LGraph V E) (hg : G.Loopless)
  (hn : Fintype.card (E ⊕ E) ≤ N) (hpos : 0 < N) (b A : ℕ)

noncomputable def finite : LocalSplit (G.splitter hg hn hpos b A) where
  ask S _ h _ := G.request hg hn S h
  agrees _ _ _ _ _ _ := rfl

noncomputable def solver (D : ScaledSolver.{max v e}) :
    LocalSplit (D.oracle G hg hn hpos b A) where
  ask S _ h _ := D.request G hg hn S h
  agrees _ _ _ _ _ _ := rfl

end LocalSplit
end GraphicMI.LGraph
