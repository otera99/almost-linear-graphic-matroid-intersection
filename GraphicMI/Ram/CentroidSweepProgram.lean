module

public import GraphicMI.Ram.CentroidSweep

/-! The complete region loop with all ten subprocedures linked. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Median Dfs WordRAM WordRAM.Sep WordRAM.Std

def prog : Program := ⟨[many 1,Region.write 2 3 4,visit 5 6 7,compute 8 9 10,Columns.emit,
  follow,prepend,eligible,gather,propagate,minimum]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (d : ℕ)

theorem meets (P : TreeCuts G T) (j : ℕ) (h : Classes ((K.hierarchy P).block j) key)
    (hs : ByHead K) (hd : Represents D K.adj inc) (hl : Search.Indexed.Labelled G T inc)
    {w : ℕ} (hw : 1 < 2^w) (hn : 4*n*n+n < 2^w) (hd' : n+d < 2^w) :
    Meets w prog 0 ((spec D K key inc ((K.hierarchy P).block j) d).withCost fun _ _ => cost K) := by
  apply many_meets D K key inc d P j h hs hw (writeP := 1) rfl
  intro p hp b hb hclear
  apply Region.write_meets D _ p key inc b.a b.v b.u b.s b.z b.rows d P K
    ((K.hierarchy P).block_nonempty j p) ((K.hierarchy P).block_good j p)
    (fun x => by simpa only [hp] using h.mem p x) hd hl
    (fun x hx => (hclear x hx).1) (fun x hx => (hclear x hx).2.1) hb
    (fun x hx => (hclear x hx).2.2.1) (fun x hx => (hclear x hx).2.2.2)
    (visitP := 2) (computeP := 3) (emitP := 4) (followP := 5) (prependP := 6)
    (testP := 7) (gatherP := 8) (scoreP := 9) (minP := 10)
    hw hn hd' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem compact {f : Vector ℕ m} (hf : CentroidRoots.Lists f T) (hn : n ≤ 2*m) :
    cost (chooseOrder G hf) ≤ 2512*m+20 := by
  have hs : Search.budget (chooseOrder G hf).adj Finset.univ ≤ 2*m :=
    (Search.build_budget G (treeLabels f)).trans_le (Nat.mul_le_mul_left 2 (treeLabels_length f))
  unfold cost
  omega

end GraphicMI.Ram.CentroidRoots.Sweep
