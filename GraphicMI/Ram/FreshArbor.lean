module

public import GraphicMI.Ram.FreshVerifySplit
public import GraphicMI.Arboricity

/-!
# Binary search on unit-profit packing calls

Budgets zero and one are read directly from the input and the initial
forest. Each larger query uses the same compact graph, unit weights
and a fresh part of the stream. The search can forget all temporary
descriptors because the two terminal budgets are read afresh.
-/

@[expose] public section
namespace GraphicMI.Ram.Fresh
open LGraph Adaptive Driver

theorem All.imp {ι β : Type*} {F : ι → Type*} {P Q : β → Prop} {t : Tree F β}
    (h : All P t) (hp : ∀ x, P x → Q x) : All Q t := by
  induction t with
  | ret x => exact hp x h
  | ask _ _ ih => exact fun x => ih x (h x)

namespace Arbor

set_option maxHeartbeats 950000
variable {m n k N b A : ℕ} {G : LGraph (Fin n) (Fin m)}
    (C : Machine N b A) (X : CentroidRoots.Source G N)
    (hn : Fintype.card (Fin m ⊕ Fin m) ≤ N)

abbrev Plan (N b A : ℕ) (α : Type*) := Tree (Tape (N := N) b A) (Option α)

noncomputable def query : (k : ℕ) → Plan N b A (G.Packed k)
  | 0 => .ret (some ⟨∅,Blocks.empty G 0⟩)
  | 1 => .ret (some ⟨selected G m,Blocks.leaf (selected_spanning G).1⟩)
  | k+2 => if h : k+2 ≤ N then C.packTree (initial X hn) (by omega) h (fun _ => 1)
           else .ret none

def Exact (B : Option (G.Packed k)) := ∀ y, B = some y → G.MaximumPacking k y.labels

theorem query_all (k : ℕ) : All Exact (query C X hn k) := by
  match k with
  | 0 =>
    intro B hb
    exact ⟨B.blocks.packing,fun S hs => (packing_zero_iff.mp hs).symm ▸ Nat.zero_le _⟩
  | 1 =>
    intro B hb
    cases hb
    refine ⟨packing_one_iff.mpr (selected_spanning G).1,fun S hs => ?_⟩
    have hle := G.rank_mono (Finset.subset_univ S)
    rwa [G.rank_forest (packing_one_iff.mp hs),rank_eq_of_spanningForest (selected_spanning G)] at hle
  | k+2 =>
    rw [query]
    split
    next h =>
      refine (pack_all C.Q C.c (fixed G N b A) () (initial X hn) (by omega) h
        (fun _ => 1) _ rfl).imp ?_
      intro x hx B hb
      refine ⟨B.blocks.packing,fun S hs => ?_⟩
      simpa using hx B hb S hs
    next => exact fun _ h => (by cases h)

def budget (m : ℕ) := Nat.clog 2 m*m+m

theorem query_bound (hk : k ≤ m) : Bound size (query C X hn k) (budget m) := by
  match k with
  | 0 => exact .ret _ _
  | 1 => exact .ret _ _
  | k+2 =>
    rw [query]
    split
    next h =>
      refine (pack_bound C.Q C.c (fixed G N b A) () (initial X hn) (by omega) h
        (fun _ => 1) _).mono ?_
      rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) (by omega : 1 < k+2))]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.clog_mono_right _ hk)) (by omega)
    next => exact .ret _ _

theorem query_bad (hA : 1 ≤ A) (hk : k ≤ m) :
    Bad (C.s.sampler A) (N^b) m (query C X hn k) (· = none) := by
  match k with
  | 0 => exact never _ (by simp)
  | 1 => exact never _ (by simp)
  | k+2 =>
    have hm : m+m ≤ N := by simpa [Fintype.card_sum] using hn
    have h : k+2 ≤ N := by omega
    rw [query,dite_eq_left h]
    have hd : k+2 ≤ 2^(Nat.clog 2 (k+2)-1+1) := by
      rw [Nat.sub_add_cancel (Nat.clog_pos (by decide) (by omega : 1 < k+2))]
      exact Nat.le_pow_clog (by decide) _
    exact (pack_bad C.Q C.c (fixed G N b A) () (initial X hn) (C.s.sampler A) (by omega)
      h (fun _ => 1) (by omega) hA (fun _ => by exact_mod_cast hA) hd).trans
      (mul_le_mul_left (Nat.cast_le.mpr (by omega : k+2-1 ≤ m)) _)

end Arbor
end GraphicMI.Ram.Fresh
