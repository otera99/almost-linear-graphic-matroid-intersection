module

public import GraphicMI.Ram.ArborMain
public import GraphicMI.Ram.ArborQueryRun
public import GraphicMI.Ram.PackCode
public import GraphicMI.Ram.ArborTime

/-! Placement of a single packing procedure shared by every search query. -/

@[expose] public section
namespace GraphicMI.Ram.ArborTrial
open WordRAM

def code (Q : Program) (c f : ℕ) :=
  [mainBody (f+3) (f+1),searchBody (f+37) (f+2) (f+17) (f+1),ColorPath.scan] ++
  (initCode (f+3) ++ (emitCode (f+17) ++ (queryCode (f+37) (f+43) ++ PackTrial.code Q c (f+43))))

variable {Q p : Program} {f c : ℕ}

theorem links (hp : p.HasAt f (code Q c f)) :
    p.procs[f]? = some (mainBody (f+3) (f+1)) ∧
    p.procs[f+1]? = some (searchBody (f+37) (f+2) (f+17) (f+1)) ∧
    p.procs[f+2]? = some ColorPath.scan ∧
    p.HasAt (f+3) (initCode (f+3)) ∧ p.HasAt (f+17) (emitCode (f+17)) ∧
    p.HasAt (f+37) (queryCode (f+37) (f+43)) ∧ p.HasAt (f+43) (PackTrial.code Q c (f+43)) := by
  have h₁ : p.HasAt (f+3) (initCode (f+3) ++ (emitCode (f+17) ++
      (queryCode (f+37) (f+43) ++ PackTrial.code Q c (f+43)))) := by
    unfold code at hp
    exact tail_at hp
  have h₂ : p.HasAt (f+17) (emitCode (f+17) ++
      (queryCode (f+37) (f+43) ++ PackTrial.code Q c (f+43))) := tail_at h₁
  have h₃ : p.HasAt (f+37) (queryCode (f+37) (f+43) ++ PackTrial.code Q c (f+43)) :=
    tail_at h₂
  exact ⟨hp.head,hp 1 (by simp [code]),hp 2 (by simp [code]),
    head_at h₁,head_at h₂,head_at h₃,tail_at h₃⟩

theorem pack_at (hp : p.HasAt f (code Q c f)) :
    p.HasAt (f+43) (PackTrial.code Q c (f+43)) :=
  (links hp).2.2.2.2.2.2

end GraphicMI.Ram.ArborTrial
