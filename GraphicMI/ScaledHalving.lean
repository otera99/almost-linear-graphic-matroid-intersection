module

public import GraphicMI.MaxFlow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int

/-!
# Balanced rounding of integral circulations

For the mathematical guarantee of Lemma 23, use the cut criterion on
odd arcs. Each unit of rounded-up flow is a correction to the floor.
The complementary rounding has the same guarantees, so one fair coin
gives the exact expectation. This existence proof does not implement
the linear-pass Euler-tour algorithm.
-/

@[expose] public section

namespace GraphicMI.MaxFlow

variable {V A : Type*} [DecidableEq V] [Fintype A] (tail head : A → V)

theorem balance_add (f g : A → ℕ) (v : V) :
    balance tail head (fun a => f a + g a) v =
      balance tail head f v + balance tail head g v := by
  rw [balance, balance, balance, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> omega

variable [Fintype V]

/-- Integral transshipment with a signed net outflow prescribed at every
vertex. Minimize total unmet supply, then use one residual augmentation. -/
theorem signed_flow_of_cuts (cap : A → ℕ) (b : V → ℤ) (hb : ∑ v, b v = 0)
    (hcut : ∀ S : Finset V, ∑ v ∈ S, b v ≤ (cut tail head cap S : ℤ)) :
    ∃ f : A → ℕ, (∀ a, f a ≤ cap a) ∧ ∀ v, balance tail head f v = b v := by
  classical
  let Box := (a : A) → Fin (cap a + 1)
  let val (x : Box) (a : A) := (x a).val
  let deficit (f : A → ℕ) (v : V) := (b v - balance tail head f v).toNat
  let z : Box := fun _ => ⟨0, Nat.zero_lt_succ _⟩
  obtain ⟨x, _, hmin⟩ := Finset.univ.exists_min_image (fun x : Box => ∑ v, deficit (val x) v)
    ⟨z, Finset.mem_univ _⟩
  let f := val x
  have hf (a : A) : f a ≤ cap a := Nat.le_of_lt_succ (x a).isLt
  have hle (s : V) : b s ≤ balance tail head f s := by
    by_contra! hs
    rcases augment_to_or_cut tail head cap f s (fun t => b t < balance tail head f t) hf with
      ⟨t, ht, g, hg, step⟩ | ⟨S, hS, ht, eq⟩
    · let y : Box := fun a => ⟨g a, Nat.lt_succ_of_le (hg a)⟩
      have ne : s ≠ t := by rintro rfl; omega
      apply (not_lt_of_ge (hmin y (Finset.mem_univ _)))
      change ∑ v, deficit g v < ∑ v, deficit f v
      apply Finset.sum_lt_sum _ ⟨s, Finset.mem_univ _, ?_⟩
      · intro v _
        simp only [deficit, step]
        by_cases h : t = v
        · subst v
          simp only [ne, ↓reduceIte]
          omega
        · simp only [ite_eq_right h]
          split <;> omega
      · simp only [deficit, step, ne.symm, ↓reduceIte]
        omega
    · have hlt : ∑ v ∈ S, balance tail head f v < ∑ v ∈ S, b v :=
        Finset.sum_lt_sum (fun v hv => le_of_not_gt (ht v hv)) ⟨s, hS, hs⟩
      exact not_lt_of_ge (hcut S) (eq ▸ hlt)
  refine ⟨f, hf, fun v => le_antisymm ?_ (hle v)⟩
  by_contra! hv
  have hlt : ∑ v, b v < ∑ v, balance tail head f v :=
    Finset.sum_lt_sum (fun x _ => hle x) ⟨v, Finset.mem_univ _, hv⟩
  simp [balance_sum, hb] at hlt

/-- A circulation splits into two circulations which differ by at most one
on each arc. This works for loops and parallel arcs with no preprocessing. -/
theorem halve (g : A → ℕ) (hg : ∀ v, balance tail head g v = 0) :
    ∃ h k : A → ℕ, (∀ v, balance tail head h v = 0) ∧ (∀ v, balance tail head k v = 0) ∧
      (∀ a, h a + k a = g a) ∧ (∀ a, 2 * h a ≤ g a + 1) ∧ (∀ a, 2 * k a ≤ g a + 1) := by
  let lo (a : A) := g a / 2
  let odd (a : A) := g a % 2
  let b (v : V) := -balance tail head lo v
  have eq (v : V) : balance tail head odd v = b v + b v := by
    have h := hg v
    have hd : g = fun a => lo a + lo a + odd a := by
      funext a
      simp only [lo, odd]
      omega
    rw [hd, balance_add, balance_add] at h
    unfold b
    omega
  have hb : ∑ v, b v = 0 := by simp [b, Finset.sum_neg_distrib, balance_sum]
  have hc (S : Finset V) : ∑ v ∈ S, b v ≤ (cut tail head odd S : ℤ) := by
    have h := balance_le_cut tail head odd odd (fun _ => le_rfl) S
    simp only [eq, Finset.sum_add_distrib] at h
    omega
  obtain ⟨f, hf, hbal⟩ := signed_flow_of_cuts tail head odd b hb hc
  let h (a : A) := lo a + f a
  let k (a : A) := g a - h a
  have heq (a : A) : h a + k a = g a := by
    have hfa := hf a
    simp only [h, k, lo, odd] at hfa ⊢
    omega
  have hzero (v : V) : balance tail head h v = 0 := by
    simp only [h, balance_add, hbal, b, add_neg_cancel]
  refine ⟨h, k, hzero, ?_, heq, ?_, ?_⟩
  · intro v
    have hsum := balance_add tail head h k v
    simp only [heq, hg, hzero, zero_add] at hsum
    exact hsum.symm
  · intro a
    have hfa := hf a
    simp only [h, lo, odd] at hfa ⊢
    omega
  · intro a
    simp only [k, h, lo]
    omega

/-- Lemma 23 in counting form. A uniform draw from `Fin (2^r)` has mean
`g a / 2^r` on every arc. The strict inequality is the integer ceiling
bound, written without division. -/
theorem halve_pow (r : ℕ) (g : A → ℕ) (hg : ∀ v, balance tail head g v = 0) :
    ∃ h : Fin (2 ^ r) → A → ℕ, (∀ i v, balance tail head (h i) v = 0) ∧
      (∀ a, ∑ i, h i a = g a) ∧ (∀ i a, 2 ^ r * h i a < g a + 2 ^ r) := by
  induction r generalizing g with
  | zero =>
    refine ⟨fun _ => g, fun _ => hg, ?_, ?_⟩
    · simp
    · simp
  | succ r ih =>
    obtain ⟨l, u, hl, hu, hsum, hle, hue⟩ := halve tail head g hg
    obtain ⟨f, hf, fs, fb⟩ := ih l hl
    obtain ⟨k, hk, ks, kb⟩ := ih u hu
    rw [pow_succ, Nat.mul_two]
    refine ⟨Fin.append f k, ?_, ?_, ?_⟩
    · intro i v
      cases i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using hf i v
      | right i => simpa only [Fin.append_right] using hk i v
    · intro a
      rw [Fin.sum_univ_add]
      simpa only [Fin.append_left, Fin.append_right, fs, ks] using hsum a
    · intro i a
      rw [Nat.add_mul]
      cases i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        have := fb i a
        have := hle a
        omega
      | right i =>
        simp only [Fin.append_right]
        have := kb i a
        have := hue a
        omega

end GraphicMI.MaxFlow
