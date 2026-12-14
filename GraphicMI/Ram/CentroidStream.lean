module

public import GraphicMI.Ram.CentroidRoots
import Mathlib.Data.List.OfFn

/-! Slicing three output columns, scratch, and representative IDs by
layer. The representative column always has one extra initialized row. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open WordRAM WordRAM.Sep WordRAM.Std

variable (L n : ℕ) (f : ℕ → List ℕ) (i : ℕ)

def chunk := (List.ofFn fun j : Fin i => f j.val).flatten
def stream := chunk f i ++ List.replicate (n*(L-i)) 0

@[simp] theorem stream_empty : stream L n f 0 = List.replicate (n*L) 0 := by simp [stream,chunk]

@[simp] theorem stream_one : stream (L+1) n f 1 = f 0 ++ List.replicate (n*L) 0 := by
  simp [stream,chunk]

@[simp] theorem stream_end : stream L n f L = chunk f L := by simp [stream]

theorem chunk_succ : chunk f (i+1) = chunk f i ++ f i := by
  unfold chunk
  rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append]
  simp

theorem chunk_len (hl : ∀ j < L, (f j).length = n) (hi : i ≤ L) :
    (chunk f i).length = n*i := by
  induction i with
  | zero => simp [chunk]
  | succ i ih =>
    rw [chunk_succ,List.length_append,hl i hi,ih (by omega),Nat.mul_succ]

variable {L n i}

theorem separate (hl : ∀ j < L, (f j).length = n) (hi : i < L) (a : ℕ) :
    Assn.list a (stream L n f i) =
      Assn.list a (chunk f i) * Assn.list (a+n*i) (List.replicate n 0) *
      Assn.list (a+n*i+n) (List.replicate (n*(L-(i+1))) 0) := by
  have he : n*(L-i) = n+n*(L-(i+1)) := by
    rw [show L-i = 1+(L-(i+1)) by omega,Nat.mul_add,Nat.mul_one]
  rw [stream,he,List.replicate_add,← List.append_assoc]
  simp only [Assn.list_append,List.length_append,chunk_len _ _ _ i hl hi.le,
    List.length_replicate,Nat.add_assoc]

theorem combine (hl : ∀ j < L, (f j).length = n) (hi : i < L) (a : ℕ) :
    Assn.list a (stream L n f (i+1)) =
      Assn.list a (chunk f i) * Assn.list (a+n*i) (f i) *
      Assn.list (a+n*i+n) (List.replicate (n*(L-(i+1))) 0) := by
  rw [stream,chunk_succ]
  simp only [Assn.list_append,List.length_append,chunk_len _ _ _ i hl hi.le,hl i hi,Nat.add_assoc]

theorem key_split (hl : ∀ j < L+1, (f j).length = n) (hi : i < L) (a : ℕ) :
    Assn.list a (stream (L+1) n f (i+1)) =
      Assn.list a (chunk f i) * Assn.list (a+n*i) (f i) *
      Assn.list (a+n*i+n) (List.replicate n 0) *
      Assn.list (a+n*i+n+n) (List.replicate (n*(L-(i+1))) 0) := by
  rw [separate _ hl (Nat.succ_lt_succ hi),chunk_succ,Assn.list_append,chunk_len _ _ _ i hl (by omega),
    Nat.mul_succ,Nat.succ_sub_succ]
  simp only [Nat.add_assoc]

theorem key_join (hl : ∀ j < L+1, (f j).length = n) (hi : i < L) (a : ℕ) :
    Assn.list a (stream (L+1) n f (i+1+1)) =
      Assn.list a (chunk f i) * Assn.list (a+n*i) (f i) *
      Assn.list (a+n*i+n) (f (i+1)) *
      Assn.list (a+n*i+n+n) (List.replicate (n*(L-(i+1))) 0) := by
  rw [combine _ hl (Nat.succ_lt_succ hi),chunk_succ,Assn.list_append,chunk_len _ _ _ i hl (by omega),
    Nat.mul_succ,Nat.succ_sub_succ]
  simp only [Nat.add_assoc]

end GraphicMI.Ram.CentroidRoots.Sweep
