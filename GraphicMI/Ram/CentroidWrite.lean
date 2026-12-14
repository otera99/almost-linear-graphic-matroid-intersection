module

public import GraphicMI.Ram.CentroidColumns

/-! Write the three sparse columns for one component in a single
forward traversal of its discovery edges, including the central vertex. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Columns

open LGraph TreeCuts Search.Indexed Median WordRAM WordRAM.Sep WordRAM.Std

wram_def emit (len,root,d,ps,cs,ls,ex,pa,br) {
  mem[ex+root] := 0
  mem[pa+root] := root+d
  mem[br+root] := 0
  for i in 0 .. len {
    x := mem[ps+(len-1-i)]
    y := mem[cs+(len-1-i)]
    e := mem[ls+(len-1-i)]
    mem[ex+y] := e
    mem[pa+y] := x+d
    if mem[br+x] {
      mem[br+y] := mem[br+x]
    } else {
      mem[br+y] := e
    }
  }
  return 0
}

variable {n m : ℕ} {G : LGraph (Fin n) (Fin m)} {T : Finset (Fin m)}
  {U : Finset (Fin n)} (t : Layer n m) (d : ℕ) (inc : Inc n m) (es : Pairs n) (r : Fin n)

def spec : Spec Unit where
  pre _ args :=
    ⨆ (ps : ℕ) (cs : ℕ) (ls : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [es.length,r.val,d,ps,cs,ls,ex,pa,br]⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) * Assn.list ls (labels inc es) *
    Assn.list ex (exits t) * Assn.list pa (parents t d) * Assn.list br (branches t)
  post _ args ret :=
    ⨆ (ps : ℕ) (cs : ℕ) (ls : ℕ) (ex : ℕ) (pa : ℕ) (br : ℕ),
    ⌜args = [es.length,r.val,d,ps,cs,ls,ex,pa,br] ∧ ret = 0⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) * Assn.list ls (labels inc es) *
    Assn.list ex (exits (fill some inc t r es)) *
    Assn.list pa (parents (fill some inc t r es) d) *
    Assn.list br (branches (fill some inc t r es))

set_option maxHeartbeats 1400000 in
theorem emit_meets (h : Order G T r U es) (hc : Labelled G T inc)
    {p : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : n+d < 2^w)
    (hp : p.procs[f]? = some emit) :
    Meets w p f ((spec t d inc es r).withCost fun _ _ => 110*U.card) := by
  have hps := parent_length es
  have hcs := child_length es
  have hls := labels_len inc es
  have hl := h.length
  have hr := r.isLt
  have hex := exits_len t
  have hpa := parents_len t d
  have hbr := branches_len t
  sep_enter
  iterate 3 sep_step
  sep_for (fun i (q : ℕ × ℕ × ℕ) =>
    ⟨[es.length,r.val,d,ps,cs,ls,ex,pa,br,i,q.1,q.2.1,q.2.2],i ≤ es.length,
     98*(es.length-i)+6,
     [Assn.list ps (parent es),Assn.list cs (child es),Assn.list ls (labels inc es),
      Assn.list ex (exits (fill some inc t r (Median.block es i))),
      Assn.list pa (parents (fill some inc t r (Median.block es i)) d),
      Assn.list br (branches (fill some inc t r (Median.block es i)))]⟩) with ⟨a,b,c⟩
  · let j := es.length-1-i
    have hj : j < es.length := by unfold j; omega
    let u := fill some inc t r (Median.block es i)
    have hex' := exits_len u
    have hpa' := parents_len u d
    have hbr' := branches_len u
    have hx : (parent es)[j] = es[j].1.val := by simp [parent]
    have hy : (child es)[j] = es[j].2.val := by simp [child]
    obtain ⟨v,hv⟩ := link inc es h hc _ (List.getElem_mem hj)
    have he : (labels inc es)[j] = v.val+1 := by simp [labels,hv,branchId,optIndex]
    obtain ⟨w₁,w₂,w₃⟩ := write u d inc _ _ v hv
    have hlt₁ := es[j].1.isLt
    have hlt₂ := es[j].2.isLt
    dsimp only [j,u] at hx hy he hlt₁ hlt₂ hex' hpa' hbr' w₁ w₂ w₃
    iterate 3 sep_step
    rw [hx] at hx_1
    rw [hy] at hy_1
    rw [he] at he_1
    subst x_1 y e
    rw [block_step _ _ hhi,fill_cons]
    iterate 3 sep_step
    · rw [ite_eq_right hcond] at w₃
      sep_run
    · rw [ite_eq_left hcond] at w₃
      sep_run
  · sep_run

end GraphicMI.Ram.CentroidRoots.Columns
