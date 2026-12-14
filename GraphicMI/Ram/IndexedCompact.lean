module

public import GraphicMI.Ram.IndexedNames
public import GraphicMI.Ram.Compact

/-! Compact all incident (index, vertex) pairs without allocating k*n cells. -/

@[expose] public section

namespace GraphicMI.Ram.Indexed
open WordRAM WordRAM.Sep WordRAM.Std

wram_def assign (pairP tagP sortP scatterP : ℕ) (n, m, src, dst, idx, u, tmp) {
  z := pairP(n,m,src,dst,idx,u,u+m)
  l := m + m
  z := tagP(u,l,tmp)
  z := sortP(tmp,tmp+l*2,l,2,0)
  s := scatterP(tmp,l,u)
  return s
}

variable {n m k : ℕ} (G : LGraph (Fin n) (Fin m)) (c : Fin m → Fin k)

def vertices := (Compact.names (keys G c)).card
noncomputable def numbered : LGraph (Fin (vertices G c)) (Fin m) :=
  Compact.graph (graph G c) (Function.Embedding.refl _) code

theorem vertices_le : vertices G c ≤ 2*m :=
  (Compact.card_le (keys G c)).trans_eq (two_mul m).symm

theorem numbered_presents :
    ∃ v, Presents (graph G c) (numbered G c) v (Function.Embedding.refl _) :=
  presents G c

theorem join_keys (u : ℕ) :
    Assn.list u (xs G c) * Assn.list (u+m) (ys G c) =
      Assn.list u (List.ofFn (keys G c)) := by
  rw [list_join u (xs_length G c), names_eq]

theorem split_numbered (u : ℕ) :
    Assn.list u (Compact.compacted (keys G c)) =
      Assn.list u (srcCells (numbered G c)) *
        Assn.list (u+m) (dstCells (numbered G c)) := by
  rw [list_join u (src_length (numbered G c))]
  exact congrArg (Assn.list u) (Compact.compacted_graph (graph G c)
    (Function.Embedding.refl _) code)

noncomputable def assignSpec : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (idx : ℕ) (u : ℕ) (tmp : ℕ),
    ⌜args = [n,m,src,dst,idx,u,tmp]⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list idx (colors c) *
    Assn.list u (List.replicate m 0) * Assn.list (u+m) (List.replicate m 0) *
    Assn.list tmp (List.replicate ((m+m)*2) 0) *
    Assn.list (tmp+(m+m)*2) (List.replicate ((m+m)*2) 0)
  post _ args s := ⨆ (src : ℕ) (dst : ℕ) (idx : ℕ) (u : ℕ) (tmp : ℕ),
    ⌜args = [n,m,src,dst,idx,u,tmp] ∧ s = vertices G c⌝ *
    Assn.list src (srcCells G) * Assn.list dst (dstCells G) * Assn.list idx (colors c) *
    Assn.list u (srcCells (numbered G c)) * Assn.list (u+m) (dstCells (numbered G c))

set_option maxHeartbeats 1500000 in
theorem assign_meets {w : ℕ} {p : Program} {f pairP tagP sortP scatterP mg cp cs : ℕ}
    (hw : 2 < 2 ^ w) (hb : ∀ i, (c i).val * n + n < 2 ^ w)
    (hp : p.procs[f]? = some (assign pairP tagP sortP scatterP))
    (hpair : p.procs[pairP]? = some pairNames)
    (htag : p.procs[tagP]? = some Compact.tag)
    (hsort : p.procs[sortP]? = some (msortRec mg cp sortP))
    (hm : p.procs[mg]? = some (mergeRec cs)) (hc : p.procs[cp]? = some copy)
    (hs : p.procs[cs]? = some copySlice)
    (hscatter : p.procs[scatterP]? = some Compact.scatter) :
    Meets w p f ((assignSpec G c).withCost fun _ _ =>
      3 * msortCost 71 17 (m+m) + 310*m + 200) := by
  have hpr := pair_meets G c (by omega) hb hpair
  have htg := Compact.tag_meets (keys G c) hw htag
  have hsrt := sort_meets (w := w) hsort hm hc hs
  have hsct := Compact.scatter_meets (keys G c) hw hscatter
  have hU := Compact.pairs_uniform (keys G c)
  have hL := Compact.pairs_length (keys G c)
  sep_enter
  sep_step
  sep_apply join_keys G c u
  iterate 2 sep_step
  sep_step from (Compact.pairs (keys G c), _, 2, 0)
  sep_step from ()
  sep_apply split_numbered G c u
  sep_run
  all_goals simp only [hL, List.length_replicate, List.length_ofFn] at *
  all_goals omega

end GraphicMI.Ram.Indexed
