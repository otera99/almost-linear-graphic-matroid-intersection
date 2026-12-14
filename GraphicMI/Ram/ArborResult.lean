module

public import GraphicMI.Ram.ArborRun
public import GraphicMI.Ram.ArborDecode
public import GraphicMI.Ram.PackResult
import Mathlib.Tactic.Positivity

/-! Constructive arboricity on one fixed program and every input size,
including the empty graph. -/

@[expose] public section
namespace GraphicMI.Ram.ArborEntry
open WordRAM MeasureTheory Filter
open scoped ENNReal

variable {m n b e M γ H : ℕ} {p : Program} {G : LGraph (Fin n) (Fin m)}

def inputWords (G : LGraph (Fin n) (Fin m)) (M b : ℕ) := raw G (max (m+m) M) (b+3)

structure RunsOn (p : Program) (γ H M b : ℕ) (G : LGraph (Fin n) (Fin m))
    (T risk : ℝ≥0∞) : Prop where
  width : wordSize γ (inputWords G M b) ≤ H * Ram.bits m
  exact : let xs := inputWords G M b
    ∀ {ω ys t}, RunsTo (wordSize γ xs) p xs ω ys t → Answer G ys
  halts : let xs := inputWords G M b
    ∀ᵐ ω ∂coins, ∃ ys t, RunsTo (wordSize γ xs) p xs ω ys t
  expected : let xs := inputWords G M b
    (∫⁻ ω, Repeat.runtime (wordSize γ xs) p xs ω ∂coins) ≤ T
  fast : let xs := inputWords G M b
    coins {ω | T < Repeat.runtime (wordSize γ xs) p xs ω} ≤ risk

theorem Delivered.runsOn {T T' : ℝ≥0∞}
    (h : Delivered p γ H (max (m+m) M) b G T) (hg : G.Loopless) (ht : T ≤ T') :
    RunsOn p γ (H*(Ram.bits M*2)) M b G T' ((m^b:ℕ):ℝ≥0∞)⁻¹ := by
  obtain ⟨hw,hr⟩ := h
  have hv := hr.mono ht ht (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr
    (Nat.pow_le_pow_left (by omega : m ≤ max (m+m) M) b)))
  refine ⟨hw.trans ?_,?_,hv.halts,hv.expected,hv.fast⟩
  · rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Raw.bits_max (m+m) M).trans
      (Nat.mul_le_mul_left _ (PackCompare.double_bits m)))
  · intro xs ω ys t hrun
    obtain ⟨B,hB,rfl⟩ := hv.correct hrun
    exact decode hg B hB

def Statement : Prop :=
  ∀ b e : ℕ, ∃ (p : Program) (γ H M : ℕ), 1 ≤ γ ∧ 2 ≤ M ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {m n : ℕ} (G : LGraph (Fin n) (Fin m)),
        G.Loopless → Raw.Names G m e →
        RunsOn p γ H M b G (Raw.budget C m δ) ((m^b:ℕ):ℝ≥0∞)⁻¹

theorem algorithm {impl : Program → ℕ → List Stmt} (src : Source impl)
    (h : PackingBudget.Uniform) : Statement := by
  intro b e
  obtain ⟨p,γ,H,hγ,hs⟩ := eventually src h b e
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hs 1 one_pos le_rfl)
  let M' := max M 2
  refine ⟨p,γ,H*(Ram.bits M'*2),M',hγ,le_max_right _ _,fun δ hδ => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs (min δ 1) (lt_min hδ one_pos) (min_le_right _ _))
  let N' := max N M'
  refine ⟨4*(N'+2)^2,Nat.succ_le_of_lt (by positivity),?_⟩
  intro m n G hg hG
  have hrun : AtSize p γ H b e (max (m+m) M') (if N' ≤ m+m then min δ 1 else 1) := by
    split
    next h => exact hN _ ((le_max_left N M').trans (h.trans (le_max_left _ _)))
    next => exact hM _ ((le_max_left M 2).trans (le_max_right _ _))
  exact (hrun G (by omega) hg (hG.mono (by omega))).runsOn hg
    (PackCompare.limit_le (m := m) (le_max_right N M') hδ)

end GraphicMI.Ram.ArborEntry
