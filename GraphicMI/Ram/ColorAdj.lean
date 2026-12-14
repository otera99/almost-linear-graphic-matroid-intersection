module

public import GraphicMI.Ram.Columns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Singly linked outgoing arc lists for directed search. -/

@[expose] public section
namespace GraphicMI.Ram.Flood
open WordRAM WordRAM.Sep

variable {n m : ℕ}

def ptr : List (Fin m) → ℕ
  | [] => 0
  | i :: _ => i.val + 1

def Chain (links : Fin m → ℕ) : List (Fin m) → Prop
  | [] => True
  | i :: is => links i = ptr is ∧ Chain links is

theorem Chain.push {links : Fin m → ℕ} {is : List (Fin m)} {e : Fin m}
    (h : Chain links is) (he : e ∉ is) (a : ℕ) :
    Chain (Function.update links e a) is := by
  induction is with
  | nil => trivial
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at he
    obtain ⟨hne,he⟩ := he
    exact ⟨by rw [Function.update_of_ne (Ne.symm hne)]; exact h.1,ih h.2 he⟩

theorem write (links : Fin m → ℕ) (i : Fin m) (a : ℕ) :
    (List.ofFn links).set i.val a = List.ofFn (Function.update links i a) := by
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have h : j < m := by simpa using hj
  by_cases he : i.val = j
  · subst j; simp
  · rw [List.getElem_set_ne he]
    simp [show (⟨j,h⟩ : Fin m) ≠ i from fun hz => he (congrArg Fin.val hz.symm)]

theorem clear : List.replicate m 0 = List.ofFn (fun _ : Fin m => (0:ℕ)) := by
  refine List.ext_getElem (by simp) fun _ _ _ => ?_
  simp

abbrev Rows (n m : ℕ) := Fin n → List (Fin m)
def heads (adj : Rows n m) := List.ofFn fun x => ptr (adj x)

theorem heads_set (adj : Rows n m) (x : Fin n) (xs : List (Fin m)) :
    (heads adj).set x.val (ptr xs) = heads (Function.update adj x xs) := by
  unfold heads
  rw [write]
  congr 1
  funext y
  by_cases hy : y = x <;> simp [hy]

def total (adj : Rows n m) := ∑ x, (adj x).length

theorem total_set (adj : Rows n m) (x : Fin n) (xs : List (Fin m)) :
    total (Function.update adj x xs) + (adj x).length = total adj + xs.length := by
  unfold total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),Function.update_self,
    ← Finset.add_sum_erase _ (fun y => (adj y).length) (Finset.mem_univ x)]
  have he : ∑ y ∈ Finset.univ.erase x, (Function.update adj x xs y).length =
      ∑ y ∈ Finset.univ.erase x, (adj y).length := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
  rw [he]; omega

structure Graph (n m : ℕ) where
  adj : Rows n m
  links : Fin m → ℕ

variable (src : Fin m → Fin n)

def push (s : Graph n m) (i : Fin m) : Graph n m :=
  ⟨Function.update s.adj (src i) (i :: s.adj (src i)),
   Function.update s.links i (ptr (s.adj (src i)))⟩

def build : ℕ → Graph n m
  | 0 => ⟨fun _ => [],fun _ => 0⟩
  | i+1 => if h : i < m then push src (build i) ⟨i,h⟩ else build i

theorem build_step (i : Fin m) :
    build src (i.val+1) = push src (build src i.val) i := by
  rw [build,dite_eq_left i.isLt]

structure Ready (s : Graph n m) (i : ℕ) : Prop where
  mem : ∀ x e, e ∈ s.adj x ↔ e.val < i ∧ src e = x
  linked : ∀ x, Chain s.links (s.adj x)
  count : total s.adj = i

theorem ready (i : ℕ) (hi : i ≤ m) : Ready src (build src i) i := by
  induction i with
  | zero =>
    exact ⟨by simp [build],fun _ => trivial,by simp [total,build]⟩
  | succ i ih =>
    let e : Fin m := ⟨i,hi⟩
    specialize ih (by omega)
    let s := build src i
    rw [show build src (i+1) = push src (build src i) e from build_step src e]
    constructor
    · intro x j
      by_cases hx : x = src e
      · subst x
        simp only [push,Function.update_self,List.mem_cons,ih.mem]
        have he : j = e ↔ j.val = i := Fin.ext_iff
        constructor
        · rintro (rfl|⟨h,h'⟩)
          · exact ⟨Nat.lt_succ_self _,rfl⟩
          · exact ⟨by omega,h'⟩
        · rintro ⟨h,h'⟩
          exact or_iff_not_imp_left.mpr fun hne => ⟨by omega,h'⟩
      simp only [push,Function.update_of_ne hx,ih.mem]
      exact and_congr_left fun hj => by
        have : j.val ≠ i := fun h => hx (hj.symm.trans (congrArg src (Fin.ext h)))
        omega
    · intro x
      have h := (ih.linked x).push
        (show e ∉ s.adj x from fun h => (lt_irrefl i) ((ih.mem x e).mp h).1)
        (ptr (s.adj (src e)))
      by_cases hx : x = src e
      · subst x
        simp only [push,Function.update_self,Chain]
        exact ⟨trivial,h⟩
      simpa only [push,Function.update_of_ne hx] using h
    · simp only [push]
      have ht := total_set s.adj (src e) (e :: s.adj (src e))
      simp only [s,List.length_cons,ih.count] at ht
      omega

end GraphicMI.Ram.Flood
