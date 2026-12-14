module

public import GraphicMI.DecodeWalk
public import GraphicMI.ScaledEulerArray

/-!
# Array exchange update

Clear the outputs of the selected inputs in one scan, then mark the
selected inputs in a second scan. Keeping these operations separate
handles an input that is also removed as an output. The first scan
charges the probe count returned by each actual invocation of `row`.
-/

@[expose] public section

namespace GraphicMI.ExchangeMask

open MaxFlow.Euler.Indexed

variable {E : Type*} {m : ℕ} (idx : E ≃ Fin m)

def support [Fintype E] (u : Vector Bool m) : Finset E :=
  Finset.univ.filter fun e => get idx u e

variable (u : Vector Bool m) (selected : E → Bool) (readRow : E → E × ℕ)

def clear (s : Vector Bool m × ℕ) (e : E) : Vector Bool m × ℕ :=
  if selected e then
    let p := readRow e
    (put idx s.1 p.1 false, s.2 + p.2)
  else s

def scan (es : List E) : Vector Bool m × ℕ :=
  es.reverse.foldl (clear idx selected readRow) (u, 0)

def update : Vector Bool m × ℕ :=
  let s := scan idx u selected readRow (indices idx)
  (Vector.ofFn (fun j => get idx s.1 (idx.symm j) || selected (idx.symm j)), s.2)

variable [DecidableEq E]

private theorem scan_spec (es : List E) (hn : es.Nodup) :
    let s := scan idx u selected readRow es
    (∀ x, get idx s.1 x = true ↔ get idx u x = true ∧
      ∀ e ∈ es, selected e = true → x ≠ (readRow e).1) ∧
    s.2 = ∑ e ∈ es.toFinset, if selected e then (readRow e).2 else 0 := by
  unfold scan
  rw [List.foldl_reverse]
  induction es with
  | nil => simp
  | cons a es ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨hm, hc⟩ := ih hnd
    rw [List.foldr_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hne)]
    cases hs : selected a
    · simp only [clear, hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hm hc ⊢
      refine ⟨fun x => ?_, hc⟩
      rw [hm]
      simp [hs]
    · simp only [clear, hs, ↓reduceIte, get_put] at hm hc ⊢
      refine ⟨fun x => ?_, hc ▸ Nat.add_comm _ _⟩
      by_cases hx : x = (readRow a).1
      · simp [hx, hs]
      rw [Function.update_of_ne hx, hm]
      simp [hx]

variable [Fintype E]

theorem update_spec (C : Finset E) (hC : ∀ e, selected e = true ↔ e ∈ C) :
    let z := update idx u selected readRow
    support idx z.1 = exchanged (support idx u) C (fun e => (readRow e).1) ∧
    z.2 = ∑ e ∈ C, (readRow e).2 := by
  have hn : (indices idx).Nodup := (List.nodup_finRange m).map idx.symm.injective
  obtain ⟨hm, hc⟩ := scan_spec idx u selected readRow _ hn
  let s := scan idx u selected readRow (indices idx)
  have hu : (indices idx).toFinset = Finset.univ := by ext; simp [mem_indices]
  have hsel : Finset.univ.filter (fun e => selected e) = C := by ext; simp [hC]
  rw [hu, ← Finset.sum_filter, hsel] at hc
  refine ⟨?_, hc⟩
  change support idx (Vector.ofFn (fun j => get idx s.1 (idx.symm j) || selected (idx.symm j))) = _
  ext x
  have hx : get idx s.1 x = true ↔ _ := hm x
  have eq := get_tabulate idx (fun e => get idx s.1 e || selected e)
  unfold support exchanged
  rw [eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, hx,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, mem_indices, hC]
  grind

end GraphicMI.ExchangeMask
