module

public import GraphicMI.Ram.PriceBuildTable

/-! Assemble all fields for the ordered price transshipment. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

wram_def make (orientP plainP billsP : ℕ) (dst,src,flow,n,p) {
  mem[dst+2] := n+1
  mem[dst+5] := p+p+n
  y := orientP(dst+6,src,flow,n,p,0)
  z := orientP(y,src,flow,n,p,1)
  a := plainP(z,n,n,0,0,1,n)
  b := billsP(a,n)
  return 2+(p+p+n)*5+(n+1)
}

def size (n p : ℕ) := rowSpace (n+1) (p+p+n)

def spec (w n p : ℕ) : Spec (Rows p × (Fin p → ℕ)) where
  pre := fun (R,x) args => ⨆ (dst : ℕ) (src : ℕ) (flow : ℕ),
    ⌜args = [dst,src,flow,n,p] ∧ 15 < 2^w ∧
      src+p*15 < 2^w ∧ dst+size n p < 2^w⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) * Assn.free dst (size n p)
  post := fun (R,x) args v => ⨆ (dst : ℕ) (src : ℕ) (flow : ℕ),
    ⌜args = [dst,src,flow,n,p] ∧ v = (fields (table R x n)).length⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) *
    Assn.list dst (Field.rows (fields (table R x n)))

variable {n p w : ℕ}

theorem split_table (dst n p : ℕ) :
    Assn.free dst (size n p) =
    Assn.list dst [0,0,0,0,0,0] * Assn.free (dst+6) (p*15) *
    Assn.free (dst+6+p*15) (p*15) * Assn.free (dst+6+(p+p)*15) (n*15) *
    Assn.free (dst+6+(p+p+n)*15) ((n+1)*3) := by
  rw [size,rowSpace_free,split_arcs,split_arcs]
  simp only [mul_assoc]
  rfl

theorem join_table (dst : ℕ) (R : Rows p) (x : Fin p → ℕ) (n : ℕ) :
    Assn.list dst [0,0,n+1,0,0,p+p+n] *
    Assn.list (dst+6) (arcListWords (List.ofFn (R.oriented x n false))) *
    Assn.list (dst+6+p*15) (arcListWords (List.ofFn (R.oriented x n true))) *
    Assn.list (dst+6+(p+p)*15) (arcListWords (List.ofFn (plainRow n n 0 0 1 n))) *
    Assn.list (dst+6+(p+p+n)*15) (bills n) =
    Assn.list dst (Field.rows (fields (table R x n))) := by
  rw [table_fields,Assn.list_append,Assn.list_append,arcListWords_length,
    augmentedEdges_length,augmentedEdges,extra,arcListWords_append,arcListWords_append,
    Assn.list_append,Assn.list_append,arcListWords_length,List.length_ofFn,
    List.length_append,arcListWords_length,arcListWords_length,List.length_ofFn,
    List.length_ofFn,← Nat.add_mul]
  simp only [mul_assoc]
  rfl

def cost (n p : ℕ) := 420*p+145*n+320

set_option maxHeartbeats 1400000 in
theorem make_meets {prog : Program} {f orientP plainP billsP oneP wr : ℕ}
    (hp : prog.procs[f]? = some (make orientP plainP billsP))
    (ho : prog.procs[orientP]? = some (orient oneP))
    (hl : prog.procs[plainP]? = some (plainArcs wr))
    (hb : prog.procs[billsP]? = some writeBills)
    (hi : prog.procs[oneP]? = some (one wr)) (hw : prog.procs[wr]? = some writeArc) :
    Meets w prog f ((spec w n p).withCost fun _ _ => cost n p) := by
  have hor := orient_meets (w := w) (p := p) ho hi hw
  have hpl := plainArcs_meets (w := w) hl hw
  have hbl := writeBills_meets (w := w) hb
  sep_enter ⟨R,x⟩ with h15 hs hd
  unfold size rowSpace at hd
  have h0 : false.toNat = 0 := rfl
  have h1 : true.toNat = 1 := rfl
  sep_apply split_table dst n p
  sep_step
  sep_step
  sep_step from (R,x,false)
  sep_step from (R,x,true)
  sep_step from n
  sep_step from n
  subst_vars
  have hj := join_table dst R x n
  rw [show dst+6+(p+p)*15 = dst+6+p*15+p*15 by omega,
    show dst+6+(p+p+n)*15 = dst+6+p*15+p*15+n*15 by omega] at hj
  sep_apply hj
  have ht := table_length R x n
  unfold cost
  sep_run

end GraphicMI.Ram.PriceBuild
