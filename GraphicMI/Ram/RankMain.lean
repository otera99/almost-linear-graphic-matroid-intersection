module

public import GraphicMI.Ram.RankArray

/-! The comparison-only integerization program for Theorem 3. The
oracle supplies a Boolean eligibility test and a Boolean comparison.
The input array is initialized to the m label positions in order. -/

@[expose] public section

namespace GraphicMI.Ram.Rank

open WordRAM WordRAM.Sep WordRAM.Std

wram_def main (sortP copyP fillP okP : ℕ) (m) {
  n := 0
  for i in 0 .. m {
    r := okP(i)
    n := n + r
  }
  z := sortP(0, m, m)
  z := fillP(0, m, m, n)
  z := copyP(m, 0, m)
  return m
}

def prog : Program := ⟨[main 1 3 4 6, msort 2 3 1, mergeBy 5, copy, fill 5]⟩

theorem prog_det : prog.IsDeterministic := by
  intro s hs
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> wram_no_rand

variable (q : Queries) (m : ℕ)

def budget (m : ℕ) := msortCost 60 17 m + 110*m + 120

def mainSpec : OSpec Unit Unit where
  pre _ args _ := ⌜args = [m]⌝ * $ (budget m : ℤ) *
    (Assn.list 0 (List.range m) * Assn.list m (List.replicate m 0))
  post _ _ _ v _ := ⌜v = m⌝ * Assn.list 0 (scores q m)

set_option maxHeartbeats 1200000 in
theorem main_meets (hq : Total q) {w : ℕ} (hw : 2 < 2 ^ w) :
    OMeets (oracle q) w prog 0 (mainSpec q m) := by
  have hw' : 1 < 2 ^ w := by omega
  have hp : prog.procs[0]? = some (main 1 3 4 6) := rfl
  have hO : (oracle q).call 0 = none := rfl
  have hok := ok_meets q (p := prog) hw'
  have hsort := sortBy_meets q (p := prog) hw' rfl rfl rfl
  have hfill := fill_meets q m hq (p := prog) hw' rfl
  have hcopy := copyBy_meets q (p := prog) (w := w) rfl
  have hlen : (scores q m).length = m := List.length_ofFn
  have hlen' := order_length q m
  sep_enter
  sep_step
  sep_for (fun i (r : ℕ) =>
    ⟨[m, eligible q i, i, r, 0], ds, i ≤ m,
      15*(m-i) + ↑(msortCost 60 17 m) + 75*m + 90,
      [Assn.list 0 (List.range m), Assn.list m (List.replicate m 0)]⟩) with r
  · have hnext := eligible_succ q i
    have hle := eligible_le q (i+1)
    sep_run
  · sep_run
  · unfold budget
    omega

end GraphicMI.Ram.Rank
