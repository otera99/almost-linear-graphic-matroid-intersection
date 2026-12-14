module

public import GraphicMI.Ram.ScaledLoop

/-! All procedures after the draws are deterministic. In particular the
embedded runner relocates the deterministic flow solver without adding
any random instructions. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM CentroidRoots

variable {Q : Program}

theorem networkCode_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ networkCode Q c f, s.NoRand := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand
  · rcases List.mem_cons.mp hs with rfl | hs
    · cases c <;> wram_no_rand
    · obtain ⟨s,hq,rfl⟩ := List.mem_map.mp hs
      exact FlowDriver.reloc_no_rand _ _ s (h s hq)

theorem Reduction.code_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ Reduction.code Q c f, s.NoRand := by
  intro s hs
  simp only [Reduction.code,List.mem_append] at hs
  rcases hs with hs | hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> wram_no_rand
  · simp only [reductionCode,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      wram_no_rand
  · exact networkCode_no_rand h _ _ _ hs

theorem Reduction.assembly_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ Reduction.assembly Q c f, s.NoRand := by
  intro s hs
  simp only [Reduction.assembly,List.mem_append] at hs
  rcases hs with hs | hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> wram_no_rand
  · simp only [Wire.code,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand
  · exact code_no_rand h _ _ _ hs

theorem Project.rounds_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ Project.rounds Q c f, s.NoRand := by
  intro s hs
  simp only [Project.rounds,Project.block,List.mem_append] at hs
  rcases hs with hs | hs | hs | hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> wram_no_rand
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> wram_no_rand
  · simp only [Project.code,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> wram_no_rand
  · exact ScaledExchange.no_rand _ _ hs
  · exact Reduction.assembly_no_rand h _ _ _ hs

namespace ForestRound

theorem steps_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ steps Q c f, s.NoRand := by
  intro s hs
  simp only [steps,service,List.mem_append] at hs
  rcases hs with hs | hs | hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> wram_no_rand
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> wram_no_rand
  · exact HierarchyRAM.deterministic _ _ hs
  · exact Project.rounds_no_rand h _ _ _ hs

theorem program_no_rand (h : Q.IsDeterministic) (c f : ℕ) :
    ∀ s ∈ program Q c f, s.NoRand := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> wram_no_rand
  · exact steps_no_rand h _ _ _ hs

end ForestRound
end GraphicMI.Ram
