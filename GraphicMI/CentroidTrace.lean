module

public import GraphicMI.CentroidWork
public import GraphicMI.SplitTrace
public import GraphicMI.SplitRequest
public import GraphicMI.ScaledTurn
import Mathlib.Tactic.Ring

/-!
# Centroid construction on sequential split traces

A trace is a list. Identical requests in different positions are charged
separately. Both forests are rebuilt at every round, including for calls
which later fail verification. The bound is uniform over all state
trajectories of the algorithms.
-/

@[expose] public section

namespace GraphicMI.LGraph

open TreeCuts.Search.Indexed

variable {V E Ω : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : LGraph V E} {T : Finset E} {K M A : ℕ}

noncomputable def TreeCuts.assemblyWork [Fintype E] (P : TreeCuts G T) (N : ℕ) :=
  let slot := numbering (TreeCuts.endpoints G T)
  layoutWork (get slot [] (labelled slot G T.toList)) P N

theorem TreeCuts.assembly_bound [Fintype E] (P : TreeCuts G T) (N : ℕ) :
    P.assemblyWork N ≤ 78 * (1 + Nat.clog 2 (2 * N)) * (Fintype.card E + 1) :=
  layoutWork_bound _ P (labelled_correct _ (numbering_spec _)).2 _

variable (G)

noncomputable def Query.layouts {t : ℕ} (q : Query E Ω K)
    (states : Fin t → ScaledState (G.subgraph q.edges) (G.subgraph q.edges)) :=
  ∑ i, (((G.subgraph q.edges).treeCuts (states i).1.property).assemblyWork K +
    ((G.subgraph q.edges).treeCuts (states i).2.property).assemblyWork K)

theorem Query.layouts_le {t : ℕ} (q : Query E Ω K)
    (states : Fin t → ScaledState (G.subgraph q.edges) (G.subgraph q.edges)) :
    q.layouts G states ≤ 156 * (1 + Nat.clog 2 (2 * K)) * t * q.size := by
  let L := 1 + Nat.clog 2 (2 * K)
  have each (i : Fin t) :
      ((G.subgraph q.edges).treeCuts (states i).1.property).assemblyWork K +
        ((G.subgraph q.edges).treeCuts (states i).2.property).assemblyWork K ≤
      156 * L * q.size := by
    refine (Nat.add_le_add (TreeCuts.assembly_bound _ _) (TreeCuts.assembly_bound _ _)).trans_eq ?_
    rw [Fintype.card_coe, size]
    unfold L
    ring
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans_eq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold L
  ring

variable {G} [Fintype Ω]

theorem SplitOracle.centroid_work (Q : G.SplitOracle Ω K M A) (n : ℕ) (S : Finset E)
    (k : ℕ) (a : E → ℤ) (τ : Fin n → Ω) {t : ℕ}
    (states : ∀ q : Query E Ω K, Fin t → ScaledState (G.subgraph q.edges) (G.subgraph q.edges)) :
    ((Q.trace n S k a τ).map fun q => q.layouts G (states q)).sum ≤
      156 * (1 + Nat.clog 2 (2 * K)) * t * (n * S.card + (k - 1)) := by
  let B := 156 * (1 + Nat.clog 2 (2 * K)) * t
  have agg (qs : List (Query E Ω K)) :
      (qs.map fun q => q.layouts G (states q)).sum ≤ B * (qs.map Query.size).sum := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (q.layouts_le G (states q)) ih
  exact (agg _).trans (Nat.mul_le_mul_left _ (Q.trace_size n S k a τ))

end GraphicMI.LGraph
