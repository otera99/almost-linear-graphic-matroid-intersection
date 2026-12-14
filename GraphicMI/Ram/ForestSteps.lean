module

public import GraphicMI.Ram.ForestService
public import GraphicMI.Ram.ForestTick

/-! Link a single iteration to the draw reader and the two services.
The choice of round and all data addresses are supplied at runtime. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM

def steps (Q : Program) (c f : ℕ) :=
  [tick (f+1) (f+2) (f+3),TrialDraw.indices] ++ service Q c (f+2)

variable {p Q : Program} {c f : ℕ} (hp : p.HasAt f (steps Q c f))

include hp

theorem at_tick : p.procs[f]? = some (tick (f+1) (f+2) (f+3)) := hp.head

theorem at_indices : p.procs[f+1]? = some TrialDraw.indices :=
  hp.get (i := 1) (by simp [steps])

theorem at_service : p.HasAt (f+2) (service Q c (f+2)) := tail_at hp

end GraphicMI.Ram.ForestRound
