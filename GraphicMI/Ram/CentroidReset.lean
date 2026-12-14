module

public import GraphicMI.Ram.CentroidSweepProgram

/-! Initializing a layer in a fresh zero-filled area only writes three
columns. All other columns already have their required initial values. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Search.Indexed Median WordRAM WordRAM.Sep WordRAM.Std

wram_def reset (n,d,mass,score,pa) {
  high := 2*n*n
  for i in 0 .. n {
    mem[mass+i] := 1
    mem[score+i] := high
    mem[pa+i] := i+d
  }
  return 0
}

variable (n m d : ℕ)

def emptyParent := List.ofFn (fun i : Fin n => i.val+d)

theorem empty_exits : Columns.exits (initial n m).rows = List.replicate n 0 := by
  simp [Columns.exits,Columns.col,initial,get_replicate,Columns.exCode,branchId,optIndex,List.ofFn_const]

theorem empty_parents : Columns.parents (initial n m).rows d = emptyParent n d := by
  simp [Columns.parents,Columns.col,initial,get_replicate,Columns.paCode,emptyParent]

theorem empty_branches : Columns.branches (initial n m).rows = List.replicate n 0 := by
  simp [Columns.branches,Columns.col,initial,get_replicate,Columns.brCode,branchId,optIndex,List.ofFn_const]

def resetSpec : Spec Unit where
  pre _ args := ⨆ (a : ℕ) (b : ℕ) (pa : ℕ),
    ⌜args = [n,d,a,b,pa]⌝ * Assn.list a (List.replicate n 0) *
    Assn.list b (List.replicate n 0) * Assn.list pa (List.replicate n 0)
  post _ args r := ⨆ (a : ℕ) (b : ℕ) (pa : ℕ),
    ⌜args = [n,d,a,b,pa] ∧ r = 0⌝ * Assn.list a (List.replicate n 1) *
    Assn.list b (List.replicate n (offset n)) * Assn.list pa (emptyParent n d)

set_option maxHeartbeats 950000 in
theorem reset_meets {P : Program} {w f : ℕ} (hw : 2 < 2^w) (hn : 4*n*n+n < 2^w)
    (hd : n+d < 2^w) (hp : P.procs[f]? = some reset) :
    Meets w P f ((resetSpec n d).withCost fun _ _ => 68*n+40) := by
  have hz : offset n < 2^w := by unfold offset; nlinarith
  have ha : 2*n < 2^w := by nlinarith
  have hb : (emptyParent n d).length = n := List.length_ofFn
  have hm : (List.replicate n 1).length = n := List.length_replicate
  have hs : (List.replicate n (offset n)).length = n := List.length_replicate
  have he : (List.replicate n 0).length = n := List.length_replicate
  sep_enter
  sep_step
  subst high
  sep_for fun i => ⟨[n,d,a,b,pa,2*n*n,i],i ≤ n,55*(n-i)+6,
    [Assn.list a ((List.replicate n 1).take i ++ (List.replicate n 0).drop i),
     Assn.list b ((List.replicate n (offset n)).take i ++ (List.replicate n 0).drop i),
     Assn.list pa ((emptyParent n d).take i ++ (List.replicate n 0).drop i)]⟩
  · sep_run
    · exact set_take_append_drop (by omega) (by omega) (by simp)
    · exact set_take_append_drop (by omega) (by omega) (by simp [offset])
    · exact set_take_append_drop (by omega) (by omega) (by simp [emptyParent])
  · sep_run

end GraphicMI.Ram.CentroidRoots.Sweep
