module

public import GraphicMI.ScaledEulerArray
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lemma 23 by indexed Euler walks

Each iteration consumes the low bit of the sample index, then computes
the selected half only. It materializes the arc loads for the next pass,
so later accesses never replay a previous walk. The exact sum of samples
is the expectation statement after clearing the denominator.
-/

@[expose] public section

namespace GraphicMI.MaxFlow.Euler.Indexed

variable {V A : Type*} {n m : ℕ}
  (ev : V ≃ Fin n) (ea : A ≃ Fin m) (tail head : A → V)

/-- Materialize just the half selected by one coin. -/
def half (g : A → ℕ) (b : Fin 2) : Vector ℕ m :=
  let mark := flags ev ea tail head g
  Vector.ofFn fun i =>
    let a := ea.symm i
    let h := rounded g (get ea mark) a
    if b = 0 then h else g a - h

def bits (r : ℕ) : Fin (2 ^ (r + 1)) ≃ Fin 2 × Fin (2 ^ r) :=
  ((finCongr (pow_succ 2 r)).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)

/-- The input index encodes all r independent fair coin draws. -/
def sample : (r : ℕ) → (A → ℕ) → Fin (2 ^ r) → Vector ℕ m
  | 0, g, _ => Vector.ofFn fun j => g (ea.symm j)
  | r + 1, g, i =>
    let p := bits r i
    let z := half ev ea tail head g p.1
    sample r (get ea z) p.2

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

theorem half_spec (g : A → ℕ) (hg : ∀ v, balance tail head g v = 0) :
    (∀ b v, balance tail head (get ea (half ev ea tail head g b)) v = 0) ∧
    (∀ a, ∑ b, get ea (half ev ea tail head g b) a = g a) ∧
    (∀ b a, 2 * get ea (half ev ea tail head g b) a ≤ g a + 1) := by
  let z := orient tail head g (indices ev) (indices ea)
  let h := rounded g z
  let k (a : A) := g a - h a
  have hz : ∀ v, balance tail head h v = 0 :=
    (orient_spec tail head g hg _ _ (mem_indices ev) (mem_indices ea)).2.2
  have eq (b : Fin 2) :
      get ea (half ev ea tail head g b) = fun a => if b = 0 then h a else k a := by
    unfold half
    dsimp only
    rw [flags_eq]
    exact get_tabulate ea (fun a => if b = 0 then h a else k a)
  have add (a : A) : h a + k a = g a := by
    unfold k h rounded
    split <;> omega
  have hk (v : V) : balance tail head k v = 0 := by
    have he := balance_add tail head h k v
    simp only [add, hg, hz, zero_add] at he
    exact he.symm
  refine ⟨?_, ?_, ?_⟩
  · intro b v
    rw [eq]
    by_cases hb : b = 0
    · simpa only [hb, ↓reduceIte] using hz v
    · simpa only [hb, ↓reduceIte] using hk v
  · intro a
    simpa only [Fin.sum_univ_two, eq, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using add a
  · intro b a
    rw [eq]
    simp only [k, h, rounded]
    split_ifs <;> omega

/-- Lemma 23, for the actual output of the vector program. -/
theorem sample_spec (r : ℕ) (g : A → ℕ) (hg : ∀ v, balance tail head g v = 0) :
    (∀ i v, balance tail head (get ea (sample ev ea tail head r g i)) v = 0) ∧
    (∀ a, ∑ i, get ea (sample ev ea tail head r g i) a = g a) ∧
    (∀ i a, 2 ^ r * get ea (sample ev ea tail head r g i) a < g a + 2 ^ r) := by
  induction r generalizing g with
  | zero =>
    have he (i) : get ea (sample ev ea tail head 0 g i) = g := get_tabulate ea g
    simp [he, hg]
  | succ r ih =>
    let h (b) := get ea (half ev ea tail head g b)
    obtain ⟨hbal, hsum, hbound⟩ := half_spec ev ea tail head g hg
    have hs (b) := ih (h b) (hbal b)
    refine ⟨?_, ?_, ?_⟩
    · exact fun i v => (hs (bits r i).1).1 (bits r i).2 v
    · intro a
      calc
        _ = ∑ p : Fin 2 × Fin (2 ^ r),
            get ea (sample ev ea tail head r (h p.1) p.2) a :=
          Fintype.sum_equiv (bits r) _ _ fun _ => rfl
        _ = _ := by
          rw [Fintype.sum_prod_type]
          exact (Finset.sum_congr rfl fun b _ => (hs b).2.1 a).trans (hsum a)
    · intro i a
      let p := bits r i
      change 2 ^ (r + 1) * get ea (sample ev ea tail head r (h p.1) p.2) a <
        g a + 2 ^ (r + 1)
      have hb : 2 * h p.1 a ≤ g a + 1 := hbound p.1 a
      have hi := (hs p.1).2.2 p.2 a
      rw [pow_succ, Nat.mul_two, Nat.add_mul]
      omega

end GraphicMI.MaxFlow.Euler.Indexed
