module

public import GraphicMI.Ram.SingleOrder

/-! Generate the initial index array in scratch space, sort it using
the real comparison oracle, and write exact integer scores. -/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank WordRAM WordRAM.Sep WordRAM.Std

wram_def prepare (sortP fillP okP : ℕ) (m, a, b) {
  n := 0
  for i in 0 .. m {
    mem[a+i] := i
    r := okP(i)
    n := n+r
  }
  z := sortP(a,b,m)
  z := fillP(a,b,m,n)
  return 0
}

variable (q : Queries) (m : ℕ)

def prepSpec : OSpec Unit Unit where
  pre _ args _ := ⨆ (a : ℕ) (b : ℕ), ⌜args = [m,a,b]⌝ *
    Assn.list a (List.replicate m 0) * Assn.list b (List.replicate m 0) *
    $ (↑(msortCost 60 17 m) + 110 * (m : ℤ) + 120)
  post _ args ds v ds' := ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [m,a,b] ∧ v = 0 ∧ ds' = ds⌝ *
      Assn.list a (order q m) * Assn.list b (scores q m)

set_option maxHeartbeats 1200000 in
theorem prepare_meets (hq : Total q) {w : ℕ} {p : Program} (hw : 2 < 2^w)
    (hp : p.procs[7]? = some (prepare 1 4 6))
    (hs : p.procs[1]? = some (msort 2 3 1)) (hm : p.procs[2]? = some (mergeBy 5))
    (hc : p.procs[3]? = some copy) (hf : p.procs[4]? = some (Rank.fill 5)) :
    OMeets (oracle q) w p 7 (prepSpec q m) := by
  have hw' : 1 < 2^w := by omega
  have hO : (oracle q).call 7 = none := rfl
  have hok := ok_meets q (p := p) hw'
  have hsort := sortBy_meets q hw' hs hm hc
  have hfill := Rank.fill_meets q m hq hw' hf
  have hlen := order_length q m
  have hl : (List.range m).length = m := List.length_range
  have hr : (List.replicate m (0:ℕ)).length = m := List.length_replicate
  sep_enter
  sep_step
  sep_for (fun i (r : ℕ) =>
    ⟨[m,a,b,eligible q i,i,r,0], ds, i ≤ m,
      28*(m-i) + ↑(msortCost 60 17 m) + 65*m + 90,
      [Assn.list a ((List.range m).take i ++ (List.replicate m 0).drop i),
       Assn.list b (List.replicate m 0)]⟩) with r
  · have hnext := eligible_succ q i
    have hle := eligible_le q (i+1)
    sep_run
    exact set_take_append_drop (by simpa using hhi) (by simp) (by simp)
  · have he := congrArg (Assn.list a) (take_append_drop_eq hl.le hr.le)
    sep_apply he
    sep_run

end GraphicMI.Ram.Single
