module

public import WordRAM.Entry
public import WordRAM.Expr
public import WordRAM.Memory
public import WordRAM.Sep.Tri

/-!
# Compiling a finite case distinction into a deterministic Word RAM

Every test reads a fixed list of words and also checks the input length.
The ordering by word width used by the caller ensures that even the
constants in a failed test fit in the current machine words.
-/

@[expose] public section
namespace GraphicMI.Ram.Tiny
open WordRAM WordRAM.Sep

variable {w i : ℕ} {xs ys : List ℕ} {p : Program} {ω : ℕ → Bool}

def fits (w : ℕ) (xs : List ℕ) := xs.length < 2^w ∧ ∀ x ∈ xs, x < 2^w

theorem input_fits {γ : ℕ} (hγ : 1 ≤ γ) (xs : List ℕ) : fits (wordSize γ xs) xs :=
  ⟨length_lt_two_pow_wordSize hγ xs, fun _ h => lt_two_pow_wordSize_of_mem hγ h⟩

theorem fits.mono {v : ℕ} (h : fits v xs) (hv : v ≤ w) : fits w xs :=
  let hle := Nat.pow_le_pow_right (show 0 < 2 by decide) hv
  ⟨h.1.trans_le hle, fun x hx => (h.2 x hx).trans_le hle⟩

theorem output_fits {t : ℕ} (h : fits w xs) (hr : RunsTo w p xs ω ys t) : fits w ys := by
  obtain ⟨o,z,he,rfl⟩ := runsTo_iff_exists_runs.mp hr
  have hw := (Runs.wordsOk he ⟨fun _ => Nat.two_pow_pos _,fun i => by
    change initMem xs i < 2^w
    by_cases hi : i < xs.length
    · simpa [initMem,List.getElem?_eq_getElem hi] using h.2 _ (List.getElem_mem hi)
    rw [zeroFrom_initMem xs i (by omega)]
    exact Nat.two_pow_pos _⟩).1
  refine ⟨by simpa using hw.1 0,?_⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact hw.2 _

def cells : ℕ → List ℕ → Expr
  | _, [] => .const 1
  | i, x::xs => .bin .mul (.bin .eq (.load (.const i)) (.const x)) (cells (i+1) xs)

def test (xs : List ℕ) : Expr :=
  .bin .mul (.bin .eq (.reg 0) (.const xs.length)) (cells 0 xs)

open Classical in
theorem cells_eval (s : State) (hw : 1 < 2^w) (hl : i+xs.length < 2^w)
    (hx : ∀ x ∈ xs, x < 2^w) :
    (cells i xs).eval w s = some (if ListAt s.mem i xs then 1 else 0) := by
  induction xs generalizing i with
  | nil => rw [cells,ite_eq_left (listAt_nil _ _)]; exact Expr.eval_const hw
  | cons x xs ih =>
    simp only [List.length_cons] at hl
    have ht := Expr.eval_eq_op (Expr.eval_load (Expr.eval_const (st := s)
      (show i < 2^w by omega))) (Expr.eval_const (hx x (by simp))) hw
    have hk := ih (i := i+1) (by omega) (fun x h => hx x (List.mem_cons_of_mem _ h))
    rw [cells,Expr.eval_mul ht hk (by split_ifs <;> first | exact hw | exact Nat.two_pow_pos _),listAt_cons]
    split_ifs <;> simp_all

def start (xs : List ℕ) := startState [xs.length] (initMem xs) 0

theorem test_eval (xs : List ℕ) (hw : 1 < 2^w) (hy : fits w ys) :
    (test ys).eval w (start xs) = some (if xs = ys then 1 else 0) := by
  have h₁ : (Expr.reg 0).eval w (start xs) = some xs.length := rfl
  have ht := Expr.eval_eq_op h₁ (Expr.eval_const hy.1) hw
  have hk := cells_eval (start xs) (i := 0) hw (by simpa using hy.1) hy.2
  have he : xs = ys ↔ xs.length = ys.length ∧ ListAt (start xs).mem 0 ys := by
    constructor
    · rintro rfl
      exact ⟨rfl,listAt_initMem _⟩
    rintro ⟨hl,h⟩
    exact List.ext_getElem hl fun i hi hj => ((listAt_initMem xs) i hi).symm.trans (h i hj)
  rw [test,Expr.eval_mul ht hk (by split_ifs <;> first | exact hw | exact Nat.two_pow_pos _)]
  split_ifs <;> simp_all

def write : ℕ → List ℕ → Stmt
  | i, [] => .ret (.const i)
  | i, x::xs => .seq (.store (.const i) (.const x)) (write (i+1) xs)

theorem write_noRand (xs : List ℕ) (i : ℕ) : (write i xs).NoRand := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih => exact ⟨trivial,ih _⟩

theorem write_runs (s : State) (hl : i+ys.length < 2^w) (hy : ∀ y ∈ ys, y < 2^w) :
    ∃ z, Runs w p ω (write i ys) s (.returned (i+ys.length)) z (4*ys.length+2) ∧
      ListAt z.mem i ys ∧ ∀ j < i, z.mem j = s.mem j := by
  induction ys generalizing s i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hl
    exact ⟨s,runs_ret_iff.mpr ⟨i,Expr.eval_const hl,rfl,rfl,rfl⟩,listAt_nil _ _,fun _ _ => rfl⟩
  | cons y ys ih =>
    simp only [List.length_cons] at hl ⊢
    let u := {s with mem := Function.update s.mem i y}
    have hw : Runs w p ω (.store (.const i) (.const y)) s .normal u 3 :=
      runs_store_iff.mpr ⟨i,y,Expr.eval_const (by omega),Expr.eval_const (hy y (by simp)),
        rfl,rfl,rfl⟩
    obtain ⟨z,hz,ht,hf⟩ := ih (i := i+1) u (by omega)
      (fun y h => hy y (List.mem_cons_of_mem _ h))
    rw [show i+(ys.length+1) = i+1+ys.length by omega]
    refine ⟨z,runs_seq_iff.mpr (.inr ⟨u,_,_,hw,hz,by omega⟩),listAt_cons.mpr ⟨?_,ht⟩,?_⟩
    · rw [hf i (by omega)]
      exact Function.update_self _ _ _
    intro j hj
    rw [hf j (by omega)]
    exact Function.update_of_ne (by omega : j ≠ i) _ _

end GraphicMI.Ram.Tiny
