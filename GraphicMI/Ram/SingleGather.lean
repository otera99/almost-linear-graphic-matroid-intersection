module

public import GraphicMI.Ram.SingleOrder

/-! Read the two endpoint columns in the order found by the real sort. -/

@[expose] public section

namespace GraphicMI.Ram.Single
open Rank WordRAM WordRAM.Sep WordRAM.Std

wram_def gather (m, src, dst, a, u, v) {
  for i in 0 .. m {
    mem[u+i] := mem[src+mem[a+i]]
    mem[v+i] := mem[dst+mem[a+i]]
  }
  return 0
}

variable {n m : ℕ} (q : Queries) (H : LGraph (Fin n) (Fin m))

def gatherSpec : Spec Unit where
  pre _ args := ⨆ (src : ℕ) (dst : ℕ) (a : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [m,src,dst,a,u,v]⌝ *
      Assn.list src (srcCells H) * Assn.list dst (dstCells H) * Assn.list a (order q m) *
      Assn.list u (List.replicate m 0) * Assn.list v (List.replicate m 0)
  post _ args r := ⨆ (src : ℕ) (dst : ℕ) (a : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [m,src,dst,a,u,v] ∧ r = 0⌝ *
      Assn.list src (srcCells H) * Assn.list a (order q m) *
      Assn.list u (srcCells (sorted q H)) * Assn.list v (dstCells (sorted q H))

theorem gather_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2^w)
    (hp : p.procs[f]? = some gather) :
    Meets w p f ((gatherSpec q H).withCost fun _ _ => 50*m+20) := by
  have ha := order_length q m
  have hs := src_length H
  have hd := dst_length H
  have hu := src_length (sorted q H)
  have hv := dst_length (sorted q H)
  have hr : (List.replicate m (0:ℕ)).length = m := List.length_replicate
  sep_enter
  sep_for fun i =>
    ⟨[m,src,dst,a,u,v,i], i ≤ m, 38*(m-i)+4,
      [Assn.list src (srcCells H),Assn.list dst (dstCells H),Assn.list a (order q m),
       Assn.list u ((srcCells (sorted q H)).take i ++ (List.replicate m 0).drop i),
       Assn.list v ((dstCells (sorted q H)).take i ++ (List.replicate m 0).drop i)]⟩
  · have hj := Rank.index_lt q m i hhi
    sep_run
    · apply set_take_append_drop (by omega) (by simp)
      simp [srcCells,sorted,LGraph.restrict,index]
    · apply set_take_append_drop (by omega) (by simp)
      simp [dstCells,sorted,LGraph.restrict,index]
  · sep_run

end GraphicMI.Ram.Single
