module

public import GraphicMI.AdaptiveReport
public import GraphicMI.AdaptiveSolver
public import GraphicMI.SavedSolver

/-!
# The actual arboricity reports from the sparse split solver

The same root sample supplies both the candidate and its residual
rank witness. Distinct outer budgets have disjoint table indices.
-/

@[expose] public section
namespace GraphicMI.ScaledSolver
open LGraph Adaptive

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

universe v e
variable {V : Type v} {E : Type e} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {N b k : ℕ} (F : ScaledSolver.{max v e}) (G : LGraph V E) (hg : G.Loopless)
  (hn : Fintype.card (E ⊕ E) ≤ N)

section Root

variable (hk : 2 ≤ k) (hK : k ≤ N)
  (t : RequestTape (Finset.univ : Finset E) k N (b+1+1) 1)

noncomputable def fromSample {B : G.Packed k}
    (he : let Z := F.request G hg hn Finset.univ hk (fun _ => 1) t
          B.labels = Z.left ∪ Z.right) : G.Endpoint k := by
  refine ⟨B,?_⟩
  by_cases hh : B.labels.card < Fintype.card E
  · have hL : 0 < k / 2 := by omega
    have hR : 0 < k - k / 2 := by omega
    let D := G.subgraph Finset.univ
    let Z := F.splitRun D (G.subgraph_loopless hg Finset.univ)
      (request_size hn Finset.univ) hL hR (fun _ => 1) (b+1+1) 1 t
    let produce := F.splitRunRank D (G.subgraph_loopless hg Finset.univ)
      (request_size hn Finset.univ) hL hR t
    exact rankFromRoot G (B := B) Z produce he hh
  · exact G.fullRank k (Nat.le_of_not_lt hh)

noncomputable def arborRoot (b : ℕ) : Tree (PackCells E k N (b+1) 1) (Option (G.Endpoint k)) :=
  let D := LocalSplit.solver G hg hn (show 0 < N from by omega) (b+1+1) 1 F
  let n := Nat.clog 2 k - 1
  .ask (0,index Finset.univ hk hK) fun t =>
    let Z := F.request G hg hn Finset.univ hk (fun _ => 1) t
    (D.descend (n+1) n Fin.succ Z.left (k/2)).bind fun l =>
    (D.descend (n+1) n Fin.succ Z.right (k-k/2)).bind fun r =>
      .ret ((Z.join l r).map fun B =>
        F.fromSample G hg hn hk t (B := ⟨Z.left ∪ Z.right,B⟩) rfl)

theorem arborRoot_none (σ : Table (PackCells E k N (b+1) 1))
    (h : F.packTrial G hg hn hk hK (fun _ => 1) (b+1) 1 (layers σ) = none) :
    (F.arborRoot G hg hn hk hK b).eval σ = none := by
  let D := LocalSplit.solver G hg hn (by omega) (b+1+1) 1 F
  have he := (D.root_eval hk hK (fun _ => 1) _ σ).trans h
  simp only [arborRoot,LocalSplit.root,Tree.eval,Tree.eval_bind] at he ⊢
  exact Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mp he)

theorem arborRoot_some (σ : Table (PackCells E k N (b+1) 1)) {B : G.Packed k}
    (h : F.packTrial G hg hn hk hK (fun _ => 1) (b+1) 1 (layers σ) = some B) :
    (F.arborRoot G hg hn hk hK b).eval σ =
      some (F.fromSample G hg hn hk (σ (0,index Finset.univ hk hK))
        (B := B) ((F.oracle G hg hn (by omega) (b+1+1) 1).accepted_labels hk hK
          (a := fun _ => 1) (layers σ) h)) := by
  let D := LocalSplit.solver G hg hn (by omega) (b+1+1) 1 F
  have he := (D.root_eval hk hK (fun _ => 1) _ σ).trans h
  simp only [arborRoot,LocalSplit.root,Tree.eval,Tree.eval_bind] at he ⊢
  obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp he
  exact Option.map_eq_some_iff.mpr ⟨A,hA,rfl⟩

theorem arborRoot_weight (σ : Table (PackCells E k N (b+1) 1)) :
    (F.arborRoot G hg hn hk hK b).weight cellSize σ ≤
      Nat.clog 2 k * Fintype.card E + (k-1) := by
  let D := LocalSplit.solver G hg hn (by omega) (b+1+1) 1 F
  have hw := D.root_size hk hK (fun _ => 1) (Nat.clog 2 k-1) σ
  simp only [arborRoot,LocalSplit.root,Tree.weight_ask,Tree.weight_bind,
    Tree.weight_ret] at hw ⊢
  exact hw.trans (by rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) hk)])

end Root

abbrev ArborKey (E : Type e) (N : ℕ) :=
  Σ i : Fin N, LayerKey E N (Nat.clog 2 (i.val+1) - 1 + 1)

abbrev ArborCell (b : ℕ) (i : ArborKey E N) := Cell (b+1+1) 1 i.2

def arborLayers : Table (ArborCell (E := E) (N := N) b) ≃ ArborTape E N b where
  toFun τ i := layers (fun u => τ ⟨i,u⟩)
  invFun τ i := τ i.1 i.2.1 i.2.2
  left_inv _ := rfl
  right_inv _ := rfl

def arborCellSize (i : ArborKey E N) := cellSize i.2

def emptyEndpoint (G : LGraph V E) : G.Endpoint 0 :=
  ⟨⟨∅,Blocks.empty G 0⟩,⟨Finset.univ,by simp⟩⟩

noncomputable def startEndpoint (G : LGraph V E) : G.Endpoint 1 :=
  ⟨⟨G.start,Blocks.leaf G.start_spanning.1⟩,⟨Finset.univ,by
    simp [rank_eq_of_spanningForest G.start_spanning]⟩⟩

noncomputable def arborAsk (b : ℕ) :
    (k : ℕ) → Tree (ArborCell (E := E) (N := N) b) (Option (G.Endpoint k))
  | 0 => .ret (some (emptyEndpoint G))
  | 1 => .ret (some (startEndpoint G))
  | j+2 =>
    if h : j+2 ≤ N then
      (F.arborRoot G hg hn (by omega) h b).embed
        (fun i => ⟨⟨j+1,h⟩,i⟩) (fun _ x => x)
    else .ret none

variable (σ : Table (ArborCell (E := E) (N := N) b))

theorem arborAsk_eval (k : ℕ) :
    (F.arborAsk G hg hn b k).eval σ = (F.informed G hg hn b).endpoint (arborLayers σ) k := by
  let Q := F.informed G hg hn b
  let τ := arborLayers σ
  match k with
  | 0 =>
    have h : Q.query τ 0 = some (emptyEndpoint G).packed := rfl
    rw [Q.endpoint_some τ h]
    rfl
  | 1 =>
    have h : Q.query τ 1 = some (startEndpoint G).packed := rfl
    rw [Q.endpoint_some τ h]
    rfl
  | j+2 =>
    rw [arborAsk]
    split
    next h =>
      rw [Tree.embed_eval]
      let i : Fin N := ⟨j+1,h⟩
      let s : Table (PackCells E (j+2) N (b+1) 1) := fun t => σ ⟨i,t⟩
      have hq : Q.query τ (j+2) =
          F.packTrial G hg hn (by omega) h (fun _ => 1) (b+1) 1 (layers s) := by
        change F.arborQuery G hg hn τ (j+2) = _
        rw [arborQuery,dite_eq_left h]
        rfl
      cases hy : Q.query τ (j+2) with
      | none =>
        rw [Q.endpoint_none τ hy]
        exact F.arborRoot_none G hg hn (by omega) h s (hq.symm.trans hy)
      | some B =>
        rw [Q.endpoint_some τ hy]
        refine (F.arborRoot_some G hg hn (by omega) h s (hq.symm.trans hy)).trans ?_
        change _ = some (⟨B,F.arborQuery_rank G hg hn τ hy⟩ : G.Endpoint (j+2))
        unfold fromSample arborQuery_rank
        by_cases hh : B.labels.card < Fintype.card E
        · simp only [show ¬ j+2 ≤ 1 by omega,hh,dite_false,dite_true]
          rw [dite_eq_left h]
          rfl
        · simp only [show ¬ j+2 ≤ 1 by omega,hh,dite_false]
    next h =>
      have hy : Q.query τ (j+2) = none := by
        change F.arborQuery G hg hn τ (j+2) = _
        rw [arborQuery,dite_eq_right h]
      exact (Q.endpoint_none τ hy).symm

theorem arborAsk_weight (k : ℕ) :
    (F.arborAsk G hg hn b k).weight arborCellSize σ ≤
      Nat.clog 2 N * Fintype.card E + N := by
  match k with
  | 0 | 1 => exact Nat.zero_le _
  | j+2 =>
    rw [arborAsk]
    split
    next h =>
      rw [Tree.embed_weight]
      let i : Fin N := ⟨j+1,h⟩
      exact (F.arborRoot_weight G hg hn (by omega) h (b := b) (fun t => σ ⟨i,t⟩)).trans
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.clog_mono_right _ h)) (by omega))
    next => exact Nat.zero_le _

end GraphicMI.ScaledSolver
