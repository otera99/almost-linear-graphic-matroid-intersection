module

public import GraphicMI.Ram.ColorDirect
public import GraphicMI.Ram.ColorCompact
public import GraphicMI.Ram.ColorVisit
import GraphicMI.Ram.AssembleCode

/-!
# RAM construction of the oriented closure graph

The two color-name columns, the merge-sort scratch, the discovery
timestamps and the traversal scratch occupy 20m words together.
-/

@[expose] public section
namespace GraphicMI.Ram.ColorPath
open WordRAM WordRAM.Sep WordRAM.Std LGraph ColorPublisher

wram_def arrows (paintP renumberP visitP directP : ℕ) (n,m,e,s,t,c,h,u,v) {
  x := mem[s+e]
  y := mem[t+e]
  q := paintP(n,m,x,s,c,h)
  q := paintP(n,m,x,t,c,h+m)
  k := renumberP(m,h,h+m+m)
  d := h+m+m+8*m
  q := visitP(k,m,h,e,d+2*m,d)
  q := directP(m,x,y,s,t,c,h,h+m,d,u,v)
  return 0
}

def arcCode (f : ℕ) :=
  [arrows (f+1) (f+5) (f+2) (f+3),paint,Twin.search (f+4) (f+12),direct,copy] ++
    (Renumber.code (f+5) ++ Flood.code (f+12))

variable {n m k w f : ℕ} {G : LGraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    {p : Program} (B : G.Blocks k S) (e : Fin m)

theorem flood_at (hp : p.HasAt f (arcCode f)) : p.HasAt (f+12) (Flood.code (f+12)) := by
  have h : p.HasAt (f+5) (Renumber.code (f+5) ++ Flood.code (f+12)) := by
    unfold arcCode at hp
    exact tail_at hp
  exact tail_at h

noncomputable def arcSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ (s : ℕ) (t : ℕ) (c : ℕ) (h : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [n,m,e.val,s,t,c,h,u,v] ∧ h+20*m < 2^w⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) * Assn.list c (colors B) *
    Assn.free h (20*m) * Assn.free u m * Assn.free v m
  post _ args z := ⨆ (s : ℕ) (t : ℕ) (c : ℕ) (h : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [n,m,e.val,s,t,c,h,u,v] ∧ z = 0⌝ *
    Assn.list s (srcCells G) * Assn.list t (dstCells G) *
    Assn.list u (srcCells (down B e)) * Assn.list v (dstCells (down B e))

theorem arcSpace (h r : ℕ) (hr : r ≤ m+m) :
    Assn.free h (20*m) =
    Assn.free h m * Assn.free (h+m) m * Assn.free (h+m+m) (8*m) *
    Assn.free (h+m+m+8*m) r * Assn.free (h+m+m+8*m+r) (2*m-r) *
    Assn.free (h+m+m+8*m+2*m) (Twin.space m r) *
    Assn.free (h+m+m+8*m+2*m+Twin.space m r) (8*m - Twin.space m r) := by
  have ht : Twin.space m r ≤ 8*m := by unfold Twin.space; omega
  rw [show 20*m = m+(m+(8*m+(2*m+8*m))) by omega,
      Assn.free_add',Assn.free_add' (h+m),Assn.free_add' (h+m+m),
      Assn.free_add' (h+m+m+8*m)]
  have hs (i j z : ℕ) (hj : j ≤ z) :
      Assn.free i z = Assn.free i j * Assn.free (i+j) (z-j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hj]
    rw [Assn.free_add']
  rw [hs _ r (2*m) (by omega),hs (h+m+m+8*m+2*m) _ _ ht]
  simp only [mul_assoc]

theorem join_keys (h : ℕ) :
    Assn.list h (List.ofFn (value B e G.src)) *
    Assn.list (h+m) (List.ofFn (value B e G.dst)) =
    Assn.list h (List.ofFn (Twin.keys (merged B e))) := by
  rw [Twin.keys,Compact.input_arrays,Assn.list_append,List.length_ofFn]
  rfl

theorem src_column (h : ℕ) : Assn.list h (srcCells G) = Assn.list h (Flood.column G.src) := rfl
theorem dst_column (h : ℕ) : Assn.list h (dstCells G) = Assn.list h (Flood.column G.dst) := rfl

def arcCost (m : ℕ) := Compact.cost (m+m) + 1500*m + 550

set_option maxHeartbeats 2200000 in
theorem arrows_meets (hp : p.HasAt f (arcCode f)) (hw : 8 < 2^w)
    (hn : n*k+n+1 < 2^w) (hm : 4*m+2 < 2^w) :
    Meets w p f ((arcSpec B e w).withCost fun _ _ => arcCost m) := by
  have h0 : p.procs[f]? = some (arrows (f+1) (f+5) (f+2) (f+3)) := hp.head
  have h1 := paint_meets B e G.src (p := p) (f := f+1)
    (hp 1 (by simp [arcCode])) hn
  have h2 := paint_meets B e G.dst (p := p) (f := f+1)
    (hp 1 (by simp [arcCode])) hn
  have hr : Twin.size (merged B e) ≤ m+m := Compact.card_le _
  have hb : p.HasAt (f+5) (Renumber.code (f+5) ++ Flood.code (f+12)) := by
    unfold arcCode at hp
    exact tail_at hp
  have h3 := Renumber.run_meets (Twin.keys (merged B e)) (lifts B e) (head_at hb)
    (by omega : 2 < 2^w) rfl (Compact.compacted_graph ..)
  have h4 := Twin.search_meets (lifts B e) e (p := p) (f := f+2) (cp := f+4)
    (hp 2 (by simp [arcCode])) (hp 4 (by simp [arcCode])) (flood_at hp)
    (by omega : Twin.size (merged B e)+(m+m)+2 < 2^w)
  have h5 := direct_meets B e (p := p) (f := f+3)
    (hp 3 (by simp [arcCode])) (by omega : 1 < 2^w)
  have hs := src_length G
  have ht := dst_length G
  have hx := src_val G e
  have hy := dst_val G e
  have hh : Twin.space m (Twin.size (merged B e)) ≤ 8*m := by unfold Twin.space; omega
  sep_enter ghost with ha
  sep_apply arcSpace h _ hr
  iterate 2 sep_step
  sep_apply src_column (G := G) s
  sep_apply dst_column (G := G) t
  clear h2
  sep_step from ()
  clear h1
  have h2 := paint_meets B e G.dst (p := p) (f := f+1)
    (hp 1 (by simp [arcCode])) hn
  sep_step from ()
  sep_apply (src_column (G := G) s).symm
  sep_apply (dst_column (G := G) t).symm
  sep_apply join_keys B e h
  sep_step from ()
  sep_step
  sep_step from ()
  have hd : ∀ d, Assn.list d (List.ofFn (Twin.visit (lifts B e) e)) =
      Assn.list d (stamps B e) := fun _ => rfl
  sep_apply hd (h+m+m+8*m)
  sep_step from ()
  sep_run
  unfold arcCost; omega

end GraphicMI.Ram.ColorPath
