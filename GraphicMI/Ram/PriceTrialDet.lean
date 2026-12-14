module

public import GraphicMI.Ram.PriceTrialCode
public import GraphicMI.Ram.StepsDet

/-! Randomness enters via the supplied perturbation and update columns.
The relocated procedure list for solving and checking uses no coins. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM CentroidRoots

variable {Q Q' : Program}

theorem PriceBuild.code_no_rand (f : ℕ) : ∀ s ∈ PriceBuild.code f, s.NoRand := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand
  · simp only [reductionCode,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      wram_no_rand

namespace PriceLink

theorem block_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ block Q c f, s.NoRand := by
  intro s hs
  simp only [block,code,List.mem_append] at hs
  rcases hs with hs|hs|hs|hs
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  · exact PriceBuild.code_no_rand _ _ hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand
  · exact networkCode_no_rand h _ _ _ hs

theorem forest_no_rand (h : Q.IsDeterministic) (h' : Q'.IsDeterministic) (c c' f : ℕ) :
    ∀ s ∈ forestCode Q Q' c c' f, s.NoRand := by
  intro s hs
  simp only [forestCode,allocCode,lastCode,List.mem_append] at hs
  rcases hs with hs|hs|hs|hs|hs|hs
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  · exact HierarchyRAM.deterministic _ _ hs
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  · exact Reduction.assembly_no_rand h _ _ _ hs
  · exact block_no_rand h' _ _ _ hs

theorem attempt_no_rand (h : Q.IsDeterministic) (h' : Q'.IsDeterministic) (c c' f : ℕ) :
    ∀ s ∈ attemptCode Q Q' c c' f, s.NoRand := by
  intro s hs
  simp only [attemptCode,List.mem_append] at hs
  rcases hs with hs|hs|hs
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  · simp only [PriceAccept.code,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand
  · exact forest_no_rand h h' _ _ _ _ hs

theorem trial_no_rand (h : Q.IsDeterministic) (h' : Q'.IsDeterministic) (c c' f : ℕ) :
    ∀ s ∈ trialCode Q Q' c c' f, s.NoRand := by
  intro s hs
  simp only [trialCode,List.mem_append] at hs
  rcases hs with hs|hs|hs|hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl <;> wram_no_rand
  · exact attempt_no_rand h h' _ _ _ _ hs
  · obtain rfl := List.mem_singleton.mp hs
    wram_no_rand
  · exact ForestRound.steps_no_rand h _ _ _ hs

end PriceLink
end GraphicMI.Ram
