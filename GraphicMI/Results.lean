module

public import GraphicMI.Ram.PairAlgorithm
public import GraphicMI.Ram.ArborAlgorithm
public import GraphicMI.Ram.PackAlgorithm
public import GraphicMI.Ram.Consequences
public import GraphicMI.Ram.RawCheck
public import GraphicMI.Ram.ArborCheck
public import GraphicMI.Ram.Tiny
public import GraphicMI.Ram.TinyPack

/-!
# Word RAM statements of Theorems 1–3 and Corollary 4

Each optimization statement fixes the confidence and input exponents before
choosing the program. A single program then works for all positive
slacks in the exponent of the running time. GraphicMI.lean
discharges the only premise of results_of_flow.
-/

@[expose] public section
namespace GraphicMI

open WordRAM
open scoped ENNReal

/-- The graph data are trusted. The candidate suffix may be any list.
On solver outputs, Raw.RunsOn.checked and ArborEntry.RunsOn.checked
also give logarithmic word-width bounds for the verifiers. -/
def Verifiers : Prop :=
  (Ram.Raw.Check.prog.IsDeterministic ∧
    ∀ {m n r : ℕ} (G : LGraph (Fin n) (Fin m)) (H : LGraph (Fin r) (Fin m))
      (a : Fin m → ℤ) (N b A : ℕ), (∀ i, (a i).natAbs ≤ A) →
      ∀ (ys : List ℕ) (ω : ℕ → Bool),
        let xs := Ram.Raw.inputWords G H a N b A ++ ys
        ∃ q t, RunsTo (wordSize 4 xs) Ram.Raw.Check.prog xs ω [q] t ∧
          t ≤ 32000*(m+1)*Ram.bits m ∧ q ≤ 1 ∧ (q = 1 ↔ Ram.Raw.Answer G H a A ys)) ∧
  (Ram.ArborCheck.prog.IsDeterministic ∧
    ∀ {m n : ℕ} (G : LGraph (Fin n) (Fin m)) (ys : List ℕ), G.Loopless →
      ∀ ω : ℕ → Bool,
        let xs := Ram.ArborCheck.input G ys
        ∃ q t, RunsTo (wordSize 4 xs) Ram.ArborCheck.prog xs ω [q] t ∧
          t ≤ 1300*(m+1)+2 ∧ q ≤ 1 ∧ (q = 1 ↔ Ram.ArborEntry.Answer G ys))

theorem verifiers : Verifiers :=
  ⟨⟨Ram.Raw.Check.deterministic, Ram.Raw.Check.verify⟩,
   ⟨Ram.ArborCheck.deterministic, Ram.ArborCheck.verify⟩⟩

structure Results : Prop where
  intersection : Ram.Raw.Statement
  arboricity : Ram.ArborEntry.Statement
  packing : Ram.PackCompare.Statement
  pair : Ram.PairEntry.Statement
  checkers : Verifiers

theorem results_of_flow (h : MinCostFlow.MinCostFlowStatement) : Results :=
  ⟨Ram.Raw.algorithm_of_flow h, Ram.ArborEntry.algorithm_of_flow h,
   Ram.PackCompare.algorithm_of_flow h, Ram.PairEntry.algorithm_of_flow h, verifiers⟩

/-- Use confidence parameter ⌈c⌉₊ for the high-probability statement in
the paper. The same integer works for every input size m ≥ 2. -/
theorem confidence (c : ℝ) (hc : 0 < c) :
    0 < ⌈c⌉₊ ∧ ∀ m : ℕ, 2 ≤ m → ∀ risk : ℝ≥0∞,
      risk ≤ ((m ^ ⌈c⌉₊ : ℕ) : ℝ≥0∞)⁻¹ → risk ≤ (m : ℝ≥0∞) ^ (-c) := by
  refine ⟨Nat.ceil_pos.mpr hc, fun m hm risk h => h.trans ?_⟩
  rw [ENNReal.rpow_neg,Nat.cast_pow,← ENNReal.rpow_natCast]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ m)) (Nat.le_ceil c))

end GraphicMI
