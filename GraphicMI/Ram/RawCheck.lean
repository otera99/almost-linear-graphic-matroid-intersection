module

public import GraphicMI.Ram.RawCheckMain
public import GraphicMI.Ram.RawCheckWidth

/-!
# Deterministic verification of the original-order result of Theorem 1

Append a candidate verbatim to the original input. No compact numbering,
inverse map, extra aggregate or trusted candidate length is required.
Even negative weights, loops and empty inputs use the same procedure.
-/

@[expose] public section
namespace GraphicMI.Ram.Raw
open WordRAM WordRAM.Sep WordRAM.Std ArborTrial
open scoped ENNReal

variable {n r m w γ H₀ M : ℕ} {p : Program} {T risk : ℝ≥0∞}
    (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
    (a : Fin m → ℤ) (N b A : ℕ)

namespace Check

theorem main_meets (ha : ∀ i, (a i).natAbs ≤ A) (raw : List ℕ) :
    let xs := words G H a N b A raw
    Meets (wordSize 4 xs) prog 0 (inputSpec xs (scratch (vertices G) (vertices H) m)
      [SplitCheck.bit (accepts G H a A raw)] (time (vertices G) (vertices H) m)) := by
  obtain ⟨hw,ht,hA,hs,hl⟩ := fits G H a N b A raw
  by_cases h : raw.length = m+m+m
  · obtain ⟨x,y,z,rfl⟩ := SplitCheck.exists_fields h
    exact checked_meets G H a N b A x y z ha hw hA hs hl
  · exact invalid_meets G H a N b A hw ht raw h

/-- The acceptance condition includes both signed price bounds, the
canonical output format, and all optimality and splitting guarantees. -/
theorem verify (ha : ∀ i, (a i).natAbs ≤ A) (raw : List ℕ) (ω : ℕ → Bool) :
    let xs := inputWords G H a N b A ++ raw
    ∃ q t, RunsTo (wordSize 4 xs) prog xs ω [q] t ∧
      t ≤ 32000*(m+1)*Ram.bits m ∧ q ≤ 1 ∧ (q = 1 ↔ Answer G H a A raw) := by
  obtain ⟨_,_,_,hs,_⟩ := fits G H a N b A raw
  obtain ⟨t,hr,ht⟩ := runsTo_inputSpec (main_meets G H a N b A ha raw) hs
    (fun _ hx => lt_two_pow_wordSize_of_mem (by decide) hx) (by simp) ω
  exact ⟨_,t,hr,ht.trans (cost_le G H),SplitCheck.bit_le _,
    SplitCheck.bit_eq.trans (accepts_iff G H a A ha raw).symm⟩

end Check

/-- A valid certificate fits a checker whose words are at most sixteen
times as wide as the words of the solver. -/
theorem Answer.checked {ys : List ℕ} (h : Answer G H a A ys) (ha : ∀ i, (a i).natAbs ≤ A)
    (hγ : 1 ≤ γ) (ω : ℕ → Bool) :
    let xs := inputWords G H a N b A
    wordSize 4 (xs ++ ys) ≤ 16 * wordSize γ xs ∧
    ∃ t, RunsTo (wordSize 4 (xs ++ ys)) Check.prog (xs ++ ys) ω [1] t ∧
      t ≤ 32000*(m+1)*Ram.bits m := by
  obtain ⟨q,t,hr,ht,_,he⟩ := Check.verify G H a N b A ha ys ω
  obtain rfl := he.mpr h
  exact ⟨Check.width_answer G H a N b A ys hγ h,t,hr,ht⟩

/-- Every halting output can be checked deterministically at logarithmic
word width. No probabilistic assumptions about the output are used. -/
theorem RunsOn.checked {ys : List ℕ} {σ : Bits} {t : ℕ}
    (h : RunsOn p γ H₀ M b A G H a T risk) (ha : ∀ i, (a i).natAbs ≤ A) (hγ : 1 ≤ γ)
    (hr : RunsTo (wordSize γ (inputWords G H a (max m M) (b+1) A)) p
      (inputWords G H a (max m M) (b+1) A) σ ys t) (ω : Bits) :
    let xs := inputWords G H a (max m M) (b+1) A ++ ys
    wordSize 4 xs ≤ 16 * (H₀ * Ram.bits m) ∧
    ∃ s, RunsTo (wordSize 4 xs) Check.prog xs ω [1] s ∧
      s ≤ 32000*(m+1)*Ram.bits m := by
  obtain ⟨hw,hv⟩ := Answer.checked G H a (max m M) (b+1) A (h.exact hr) ha hγ ω
  exact ⟨hw.trans (Nat.mul_le_mul_left _ h.width),hv⟩

end GraphicMI.Ram.Raw
