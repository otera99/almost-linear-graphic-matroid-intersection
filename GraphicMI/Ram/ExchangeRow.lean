module

public import GraphicMI.Ram.ExchangeSelect

/-! A call that translates the encoded starting pointer to an output edge. -/

@[expose] public section
namespace GraphicMI.Ram.Exchange
open WordRAM WordRAM.Sep Gates Euler

variable {V E D O : Type*} {G : LGraph V E} {N : Gates E O D} {m d w : ℕ}
  (idx : E ≃ Fin m) (gd : D ≃ Fin d) (H : N.Realization G)
  (f : Arc E O D → ℕ) (bound : ℕ)

wram_def readRow (chase : ℕ) (flow,up,out,bound,edge,start) {
  if start {
    o := chase(flow,up,out,bound,start-1)
    return o
  } else {
    return edge
  }
}

def rowSpec : Spec E where
  pre e args := ⨆ (flow : ℕ) (up : ℕ) (out : ℕ),
    ⌜args = [flow,up,out,bound,(idx e).val,ptr gd (N.entry e (firstSide f e))]⌝ *
      Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
      Assn.list out (labels idx gd H)
  post e args r := ⨆ (flow : ℕ) (up : ℕ) (out : ℕ),
    ⌜args = [flow,up,out,bound,(idx e).val,ptr gd (N.entry e (firstSide f e))] ∧
      r = (idx (H.row bound f e).1).val⌝ *
      Assn.list flow (table gd (exitFlow f)) * Assn.list up (parent gd N) *
      Assn.list out (labels idx gd H)

theorem row_meets {p : Program} {j chase : ℕ} (hp : p.procs[j]? = some (readRow chase))
    (hc : p.procs[chase]? = some follow) (hw : 1 < 2^w) :
    Meets w p j ((rowSpec idx gd H f bound).withCost fun e _ =>
      50*(H.row bound f e).2+50) := by
  have hh := follow_meets idx gd H f hc hw
  sep_enter e
  sep_step
  · obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp
      (show N.entry e (firstSide f e) ≠ none by intro hx; rw [hx,ptr] at hcond; contradiction)
    have hs : ptr gd (N.entry e (firstSide f e)) = (gd x).val+1 := by rw [hx,ptr]
    have hr : H.row bound f e =
        (H.label (N.chase f bound x).1,bound - (N.chase f bound x).2) := by
      simp [Realization.row,hx]
    have hv := chase_length f N bound x
    sep_step from (bound,x)
    sep_run
    rw [hr]; dsimp only; omega
  · have hx : N.entry e (firstSide f e) = none := by
      cases hx : N.entry e (firstSide f e) with
      | none => rfl
      | some x => rw [hx,ptr] at hcond; omega
    have hr : H.row bound f e = (e,0) := by simp [Realization.row,hx]
    sep_run

end GraphicMI.Ram.Exchange
