module

public import GraphicMI.Ram.PriceBuildColumns

/-! Construct the ordered augmented table and all three auxiliary
columns of the price driver from arc rows and the last flow. -/

@[expose] public section

namespace GraphicMI.Ram.PriceBuild
open WordRAM WordRAM.Sep MinCostFlow

variable {n p : ℕ} (R : Rows p) (x : Fin p → ℕ) (V : Rows (p+p+n))

theorem open_table (hv : V.edges = augmentedEdges R x n) (dst : ℕ) :
    Assn.list dst (Field.rows (fields (table R x n))) =
    Assn.list dst [0,0,n+1,0,0,p+p+n] * Assn.list (dst+6) V.fields *
    Assn.list (dst+6+(p+p+n)*15) (bills n) := by
  rw [Rows.fields,hv,table_fields,Assn.list_append,Assn.list_append,
    arcListWords_length,augmentedEdges_length,mul_assoc]
  rfl

wram_def surface (makeP flattenP : ℕ) (dst,src,flow,u,v,c,n,p,lim) {
  len := makeP(dst,src,flow,n,p)
  z := flattenP(dst+6,u,v,c,p+p+n,lim)
  return len
}

def surfaceSpec (w U : ℕ) : Spec Unit where
  pre _ args := ⨆ (dst : ℕ) (src : ℕ) (flow : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [dst,src,flow,u,v,c,n,p,U] ∧ 15 < 2^w ∧
      src+p*15 < 2^w ∧ dst+size n p < 2^w⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) * Assn.free dst (size n p) *
    Assn.free u (p+p+n) * Assn.free v (p+p+n) * Assn.free c (p+p+n)
  post _ args r := ⨆ (dst : ℕ) (src : ℕ) (flow : ℕ) (u : ℕ) (v : ℕ) (c : ℕ),
    ⌜args = [dst,src,flow,u,v,c,n,p,U] ∧ r = (fields (table R x n)).length⌝ *
    Assn.list src R.fields * Assn.list flow (List.ofFn x) *
    Assn.list dst (Field.rows (fields (table R x n))) *
    Assn.list u (List.ofFn V.src) * Assn.list v (List.ofFn V.dst) *
    Assn.list c (List.ofFn (V.weight U))

def surfaceCost (n p : ℕ) := cost n p + 110*(p+p+n)+120

theorem surface_meets {w f makeP flattenP U : ℕ} {prog : Program}
    (hp : prog.procs[f]? = some (surface makeP flattenP))
    (hm : Meets w prog makeP ((spec w n p).withCost fun _ _ => cost n p))
    (hf : prog.procs[flattenP]? = some flatten)
    (hv : V.edges = augmentedEdges R x n) (hb : ∀ i, U+(V.cost i).natAbs < 2^w) :
    Meets w prog f ((surfaceSpec R x V w U).withCost fun _ _ => surfaceCost n p) := by
  have hfl := flatten_meets V hf hb
  sep_enter z with hw hs hd
  have hroom := hd
  unfold size rowSpace at hroom
  sep_step from (R,x)
  sep_apply open_table R x V hv dst
  sep_step from ()
  sep_apply (open_table R x V hv dst).symm
  unfold surfaceCost
  sep_run

end GraphicMI.Ram.PriceBuild
