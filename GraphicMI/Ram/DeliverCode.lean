module

public import GraphicMI.Ram.DeliverSplit
public import GraphicMI.Ram.StepsDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic block for all scaled rounds and preparation of both
recursive calls. Neither child subroutine is included in this charge. -/

@[expose] public section
namespace GraphicMI.Ram.ForestRound
open WordRAM CentroidRoots Reduction FlowDriver LGraph Filter

def code (Q : Program) (c f : ℕ) :=
  [deliver (f+19) (f+1)] ++ (Child.code (f+1) ++ program Q c (f+19))

theorem code_parts {Q p : Program} {c f : ℕ} (hp : p.HasAt f (code Q c f)) :
    p.procs[f]? = some (deliver (f+19) (f+1)) ∧
    p.HasAt (f+1) (Child.code (f+1)) ∧ p.HasAt (f+19) (program Q c (f+19)) := by
  have h : p.HasAt (f+1) (Child.code (f+1) ++ program Q c (f+19)) := tail_at hp
  exact ⟨hp.head,head_at h,tail_at h⟩

theorem code_no_rand {Q : Program} (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ code Q c f, s.NoRand := by
  intro s hs
  simp only [code,List.mem_append] at hs
  rcases hs with hs | hs | hs
  · simp only [List.mem_singleton] at hs
    subst s
    wram_no_rand
  · simp only [Child.code,Child.block,Child.bootBlock,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with (rfl|rfl|rfl) | (rfl|rfl|rfl) |
       (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_no_rand
  · exact program_no_rand h _ _ _ hs

def Slack (N j : ℕ) (δ : ℝ) :=
  2 ≤ Real.log ((N : ℝ)+2) ∧ Real.log ((N : ℝ)+2)^(j+1) * ((Child.rate N : ℝ) + 200)
    ≤ ((N : ℝ)+2)^δ

theorem eventually_slack (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Slack N j δ := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hN).eventually (eventually_ge_atTop 2),
    polylog_le_rpow 300000 (j+2) hδ] with N hn hl hp
  change 2 ≤ Real.log ((N : ℝ)+2) at hl
  have hL : 0 ≤ Real.log ((N : ℝ)+2) := by linarith
  have hh : 1 + Nat.clog 2 (2*N) ≤ 12 * (Nat.log 2 N + 1) := by
    have := classBudget_lower N
    have := classBudget_upper N
    omega
  have hu := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hu
  have hs : (Child.rate N : ℝ)+200 ≤ 300000 * Real.log ((N : ℝ)+2) := by
    unfold Child.rate Boot.rate
    push_cast
    linarith [log_control hn]
  refine ⟨hl,(mul_le_mul_of_nonneg_left hs (pow_nonneg hL _)).trans ?_⟩
  exact (le_of_eq (by ring)).trans hp

theorem Slack.add {N j m t : ℕ} {δ : ℝ} (h : Slack N j δ) (hm : m ≤ N)
    (A B : Finset (Fin m))
    (ht : Real.log ((N : ℝ)+2)^(j+1) * (t : ℝ) ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ) :
    Real.log ((N : ℝ)+2)^j * ((t + Child.bothTime m A.card B.card + 200 : ℕ) : ℝ)
      ≤ (m+1 : ℝ) * ((N : ℝ)+2)^δ := by
  obtain ⟨hl,hs⟩ := h
  let L := Real.log ((N : ℝ)+2)
  have hp : 0 ≤ L := by unfold L; linarith
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Child.bothTime_le hm A B)
  push_cast at hc ⊢
  have hy : L^(j+1) * ((Child.bothTime m A.card B.card : ℝ)+200) ≤
      (m+1 : ℝ) * ((N : ℝ)+2)^δ := by
    calc
      _ ≤ L^(j+1) * (((Child.rate N : ℝ)+200)*(m+1)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
        linarith [Nat.cast_nonneg (α := ℝ) m]
      _ = (m+1 : ℝ) * (L^(j+1)*((Child.rate N : ℝ)+200)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hz := mul_le_mul_of_nonneg_right hl (show 0 ≤ L^j *
    (t + (Child.bothTime m A.card B.card : ℝ) + 200) by positivity)
  change 2 ≤ L at hl
  change L^(j+1) * (t : ℝ) ≤ _ at ht
  change L^j * _ ≤ _
  change 2 * _ ≤ L * _ at hz
  rw [pow_succ] at ht hy
  linarith only [ht,hy,hz]

end GraphicMI.Ram.ForestRound
