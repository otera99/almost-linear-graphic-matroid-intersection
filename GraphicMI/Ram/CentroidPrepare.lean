module

public import GraphicMI.Ram.CentroidTwins

/-! A single program prepares the reusable adjacency of a compact forest. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Dfs.Lists

open LGraph TreeCuts Search EntryScan WordRAM WordRAM.Sep WordRAM.Std
open GraphicMI.Ram.CentroidRoots.Prefix

wram_def prepare (expandP linksP : ℕ) (m,src,dst,flag,fst,l,r,b,nxt,deg) {
  k := expandP(m,src,dst,flag,l,r,b)
  u := linksP(k,l,fst,nxt,deg)
  return k
}

def prog : Program := ⟨[prepare 1 2,expand,links]⟩

theorem deterministic : prog.IsDeterministic := by
  intro s hs
  simp only [prog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> wram_no_rand

variable {n m : ℕ} {T : Finset (Fin m)} (G : LGraph (Fin n) (Fin m)) (a : Fin m → ℕ)

def prepareSpec : Spec Unit where
  pre _ args :=
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (b : ℕ) (nxt : ℕ) (deg : ℕ),
    ⌜args = [m,src,dst,flag,fst,l,r,b,nxt,deg]⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) * Assn.list flag (List.ofFn a) *
    Assn.list fst (List.replicate n 0) * Assn.list l (List.replicate (2*count a m) 0) *
    Assn.list r (List.replicate (2*count a m) 0) * Assn.list b (List.replicate (2*count a m) 0) *
    Assn.list nxt (List.replicate (2*count a m) 0) * Assn.list deg (List.replicate n 0)
  post _ args ret :=
    let xs := both G (kept a m)
    let D := data xs
    ⨆ (src : ℕ) (dst : ℕ) (flag : ℕ) (fst : ℕ) (l : ℕ) (r : ℕ) (b : ℕ) (nxt : ℕ) (deg : ℕ),
    ⌜args = [m,src,dst,flag,fst,l,r,b,nxt,deg] ∧ ret = 2*count a m⌝ *
    Assn.list src (names G.src) * Assn.list dst (names G.dst) * Assn.list flag (List.ofFn a) *
    Assn.list fst (List.ofFn D.first) * Assn.list l (names D.src) * Assn.list r (names D.dst) *
    Assn.list b (List.ofFn D.label) * Assn.list nxt (List.ofFn D.next) *
    Assn.list deg (List.ofFn (degrees xs))

set_option maxHeartbeats 1300000 in
theorem prepare_meets {P : Program} {w f expandP linksP : ℕ} (hw : 2 < 2^w) (hm : 2*m < 2^w)
    (hp : P.procs[f]? = some (prepare expandP linksP))
    (he : P.procs[expandP]? = some expand)
    (hl : P.procs[linksP]? = some links) :
    Meets w P f ((prepareSpec G a).withCost fun _ _ => 290*m+130) := by
  have hc := count_le a m
  have hb : (both G (kept a m)).length = 2*count a m := both_len ..
  have hex := expand_meets G a hw hm he
  have hli := links_meets (w := w) (both G (kept a m)) (by omega) (by omega) hl
  sep_enter
  sep_step from (List.replicate (2*count a m) 0,List.replicate (2*count a m) 0,
    List.replicate (2*count a m) 0)
  sep_step from (List.replicate (2*count a m) 0)
  sep_run

theorem meets {w : ℕ} (hw : 2 < 2^w) (hm : 2*m < 2^w) :
    Meets w prog 0 ((prepareSpec G a).withCost fun _ _ => 290*m+130) :=
  prepare_meets G a (expandP := 1) (linksP := 2) hw hm rfl rfl rfl

theorem active (f : Vector ℕ m) : kept (Sparse.maskBit f) m = treeLabels f := by
  rw [Sparse.labels]
  simp

theorem represents (P : TreeCuts G T) {f : Vector ℕ m} (hf : CentroidRoots.Lists f T)
    {inc : Columns.Inc n m} (hl : Indexed.Labelled G T inc) :
    Represents (data (both G (kept (Sparse.maskBit f) m))) (chooseOrder G hf).adj inc := by
  rw [active]
  exact valid _ _ P hl (fun _ he => (hf _).mp he)

theorem degrees_eq {f : Vector ℕ m} (hf : CentroidRoots.Lists f T) :
    degrees (both G (kept (Sparse.maskBit f) m)) = fun x => ((chooseOrder G hf).adj x).length := by
  rw [active]
  funext x
  rw [degrees,adjacency]
  rfl

end GraphicMI.Ram.CentroidRoots.Dfs.Lists
