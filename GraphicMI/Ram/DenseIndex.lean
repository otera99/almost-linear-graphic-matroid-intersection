module

public import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Induction
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Vector.Basic

/-!
# Dense indices for a sparse address space

Scan the distinct occupied addresses, writing the running count into
their slots. Store the same list as an array for the inverse mapping.
Unused cells can contain any value, including zero.
-/

@[expose] public section

namespace GraphicMI.Ram.DenseIndex

variable {α : Type*} {n : ℕ} (j : α ≃ Fin n) (xs : List α)

structure State (n : ℕ) where
  next : ℕ
  slots : Vector ℕ n

def step (s : State n) (x : α) :=
  State.mk (s.next+1) (s.slots.set (j x).val s.next)

def run := xs.foldl (step j) ⟨0,Vector.replicate n 0⟩

def keys : Vector α xs.length := ⟨xs.toArray,by simp⟩

def position (x : α) := (run j xs).slots[(j x).val]

def key (i : Fin xs.length) := (keys xs)[i.val]

theorem key_eq (i : Fin xs.length) : key xs i = xs.get i := by
  simp [key,keys]

theorem count : (run j xs).next = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    change (run j l).next = _ at ih
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
    rw [run] at ih
    simp [ih]

theorem exact_position (h : xs.Nodup) (i : ℕ) (hi : i < xs.length) :
    position j xs xs[i] = i := by
  induction xs using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l x ih =>
    obtain ⟨hl,_,hx⟩ := List.nodup_append.mp h
    have hs : run j (l ++ [x]) = step j (run j l) x := by
      simp [run]
    by_cases hlt : i < l.length
    · have hn : (j x).val ≠ (j l[i]).val :=
        fun e => hx _ (List.getElem_mem hlt) _ (by simp) (j.injective (Fin.ext e)).symm
      rw [List.getElem_append_left hlt,position,hs,step]
      dsimp only
      rw [Vector.getElem_set_ne _ _ hn]
      exact ih hl hlt
    have he : i = l.length := by simp at hi; omega
    subst i
    rw [List.getElem_append_right le_rfl,position,hs,step]
    simp [count]

variable {xs}

theorem position_key (h : xs.Nodup) (i : Fin xs.length) :
    position j xs (key xs i) = i.val := by
  rw [key_eq]
  exact exact_position _ _ h _ i.isLt

theorem position_lt (h : xs.Nodup) {x : α} (hx : x ∈ xs) :
    position j xs x < xs.length := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  rw [← key_eq,position_key _ h]
  exact i.isLt

theorem key_position (h : xs.Nodup) {x : α} (hx : x ∈ xs) :
    key xs ⟨position j xs x,position_lt _ h hx⟩ = x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  have he : (⟨position j xs (xs.get i),position_lt _ h (List.get_mem _ _)⟩ : Fin xs.length) = i :=
    Fin.ext (by dsimp only; rw [← key_eq,position_key _ h])
  rw [he,key_eq]

variable {p : α → Prop}

/-- No searches or inverse-by-choice operations occur in either direction. -/
def order (h : xs.Nodup) (hp : ∀ x, x ∈ xs ↔ p x) : Subtype p ≃ Fin xs.length where
  toFun x := ⟨position j xs x.val,position_lt _ h ((hp x.val).mpr x.property)⟩
  invFun i := ⟨key xs i,(hp _).mp (by rw [key_eq]; exact List.get_mem _ _)⟩
  left_inv x := Subtype.ext (key_position j h ((hp x.val).mpr x.property))
  right_inv i := Fin.ext (position_key j h i)

end GraphicMI.Ram.DenseIndex
