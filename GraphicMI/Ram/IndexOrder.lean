module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.OfFn

/-! Explicit indices for concatenating arrays. A two-column table stores
all entries of the false column followed by all entries of the true one. -/

@[expose] public section
namespace GraphicMI.Ram.IndexOrder

variable {A B C : Type*} {m n : ℕ} (p : A ≃ Fin m) (q : B ≃ Fin n)

def cat : A ⊕ B ≃ Fin (m+n) :=
  (Equiv.sumCongr p q).trans finSumFinEquiv

@[simp] theorem left (a : A) : (cat p q (.inl a)).val = (p a).val := rfl

@[simp] theorem right (b : B) : (cat p q (.inr b)).val = m + (q b).val := rfl

theorem uncat₁ (i : Fin m) :
    (cat p q).symm (i.castLE (Nat.le_add_right m n)) = .inl (p.symm i) := by
  apply (cat p q).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp

theorem uncat₂ (i : Fin n) :
    (cat p q).symm (i.natAdd m) = .inr (q.symm i) := by
  apply (cat p q).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp

def choice (A : Type*) : A × Bool ≃ A ⊕ A where
  toFun x := if x.2 then .inr x.1 else .inl x.1
  invFun := Sum.elim (fun a => (a,false)) (fun a => (a,true))
  left_inv := by rintro ⟨a,_|_⟩ <;> rfl
  right_inv := by rintro (a | a) <;> rfl

def columns : A × Bool ≃ Fin (m+m) := (choice A).trans (cat p p)

@[simp] theorem false_val (a : A) : (columns p (a,false)).val = (p a).val := rfl

@[simp] theorem true_val (a : A) : (columns p (a,true)).val = m + (p a).val := rfl

def tab (f : A → C) : List C := List.ofFn fun i => f (p.symm i)

@[simp] theorem length_tab (f : A → C) : (tab p f).length = m := List.length_ofFn

@[simp] theorem tab_apply (f : A → C) (a : A) :
    (tab p f)[(p a).val]'(by simp) = f a := by simp [tab]

theorem tab_map {X : Type*} (f : A → C) (g : C → X) :
    (tab p f).map g = tab p (fun i => g (f i)) := by
  simp [tab,List.map_ofFn,Function.comp_def]

theorem tab_cat (f : A ⊕ B → C) :
    tab (cat p q) f = tab p (fun i => f (.inl i)) ++ tab q (fun i => f (.inr i)) := by
  unfold tab
  rw [List.ofFn_add]
  simp only [uncat₁,uncat₂]

theorem tab_columns (f : A × Bool → C) :
    tab (columns p) f = tab p (fun i => f (i,false)) ++ tab p (fun i => f (i,true)) := by
  change tab (cat p p) (fun x => f ((choice A).symm x)) = _
  rw [tab_cat]
  rfl

def single : Unit ≃ Fin 1 := finOneEquiv.symm

@[simp] theorem single_val (u : Unit) : (single u).val = 0 := by
  have h := (single u).isLt
  omega

@[simp] theorem tab_single (f : Unit → C) : tab single f = [f ()] := by
  simp [tab, List.ofFn_succ]

end GraphicMI.Ram.IndexOrder
