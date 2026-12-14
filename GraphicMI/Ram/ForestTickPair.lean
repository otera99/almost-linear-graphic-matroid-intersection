module

public import GraphicMI.Ram.ForestTickSpec

/-! Consume the designated pair of indices, preserving the tape. -/

@[expose] public section

namespace GraphicMI.Ram.ForestRound

open WordRAM WordRAM.Sep CentroidRoots

variable {m n r N : ℕ} {G : LGraph (Fin n) (Fin m)} {H : LGraph (Fin r) (Fin m)}
  {T U : Finset (Fin m)} (X : Source G N) (Y : Source H N)
  (ht : G.SpanningForest T) (hu : H.SpanningForest U) (C : CostBuffer m) (k l : ℕ)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem tick_pair {p : Program} {w f pick pairP splitP c t a b pos div : ℕ}
    {draws xs : List ℕ} {S P : Finset (Fin m)}
    (hp : p.procs[f]? = some (tick pick pairP splitP))
    (hidx : Meets w p pick ((TrialDraw.indexSpec draws pos div a b).withCost fun _ _ => 36))
    (hpair : Meets w p pairP ((pairSpec X Y ht hu C k l a b S P w c xs).withCost
      fun _ _ => t)) :
    Meets w p f ((tickPairSpec X Y ht hu C k l draws pos div S P w c xs).withCost fun _ _ =>
      t + 200) := by
  sep_enter u with hpos
  sep_step from (0 : ℕ)
  iterate 4 sep_step
  sep_step from ()
  sep_run

end GraphicMI.Ram.ForestRound
