module

public import GraphicMI.Ram.CentroidOne

/-! All the procedures of one pass of the compact centroid hierarchy. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Sweep

open LGraph TreeCuts Median Dfs WordRAM WordRAM.Sep WordRAM.Std

def layerProg : Program := ⟨[one 1 2 3 4,reset,Schedule.group,many 5,Columns.advance,
  Region.write 6 7 8,visit 9 10 11,compute 12 13 14,Columns.emit,
  follow,prepend,eligible,gather,propagate,minimum]⟩

theorem layerProg_det : layerProg.IsDeterministic := by
  intro s hs
  simp only [layerProg,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wram_no_rand

variable {n m k : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  (D : Darts n m k) (K : Selector G T) (key : Fin n → Fin n)
  (inc : Columns.Inc n m) (d : ℕ)

theorem layer_meets (P : TreeCuts G T) (j : ℕ) (h : Classes ((K.hierarchy P).block j) key)
    (hs : ByHead K) (hd : Represents D K.adj inc) (hl : Search.Indexed.Labelled G T inc)
    {w : ℕ} (hw : 2 < 2^w) (hn : 4*n*n+n < 2^w) (hd' : n+d < 2^w)
    (hb : Search.budget K.adj Finset.univ < 2^w) :
    Meets w layerProg 0 ((oneSpec D K key inc ((K.hierarchy P).block j) d).withCost
      fun _ _ => oneCost K) := by
  apply one_meets D K key inc _ d hw hn hd' hb
    (resetP := 1) (groupP := 2) (manyP := 3) (advanceP := 4) rfl rfl rfl _ rfl
  have hw' : 1 < 2^w := by omega
  apply many_meets D K key inc d P j h hs hw' (writeP := 5) rfl
  intro p hp b hb hclear
  exact Region.write_meets D _ p key inc b.a b.v b.u b.s b.z b.rows d P K
    ((K.hierarchy P).block_nonempty j p) ((K.hierarchy P).block_good j p)
    (fun x => by simpa only [hp] using h.mem p x) hd hl
    (fun x hx => (hclear x hx).1) (fun x hx => (hclear x hx).2.1) hb
    (fun x hx => (hclear x hx).2.2.1) (fun x hx => (hclear x hx).2.2.2)
    (visitP := 6) (computeP := 7) (emitP := 8) (followP := 9) (prependP := 10)
    (testP := 11) (gatherP := 12) (scoreP := 13) (minP := 14)
    hw' hn hd' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem one_compact {f : Vector ℕ m} (hf : CentroidRoots.Lists f T) (hn : n ≤ 2*m) :
    oneCost (chooseOrder G hf) ≤ 3014*m+260 := by
  have hh := compact (G := G) hf hn
  unfold oneCost
  omega

end GraphicMI.Ram.CentroidRoots.Sweep
