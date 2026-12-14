module

public import GraphicMI.Ram.CentroidScores
public import GraphicMI.Ram.CentroidCollect

/-! Word RAM distance rerooting. Shifted scores keep the subtraction
nonnegative on every visited edge, including the extreme case of a path. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Median

open WordRAM WordRAM.Sep WordRAM.Std

wram_def propagate (len,d,ps,cs,a,z) {
  for i in 0 .. len {
    x := mem[ps+(len-1-i)]
    y := mem[cs+(len-1-i)]
    mem[z+y] := mem[z+x] + d - (mem[a+y] + mem[a+y])
  }
  return 0
}

variable {n : ℕ} (es : Pairs n)

def block (i : ℕ) := (es.reverse.take i).reverse

@[simp] theorem block_zero : block es 0 = [] := by simp [block]
@[simp] theorem block_full : block es es.length = es := by
  simp [block,List.take_of_length_le]
theorem block_le (i : ℕ) : (block es i).length ≤ i := by simp [block]
theorem block_step (i : ℕ) (h : i < es.length) :
    block es (i+1) = es[es.length-1-i] :: block es i := by
  rw [block,List.take_add_one,List.getElem?_eq_getElem (by simpa using h),
    List.getElem_reverse,List.reverse_append]
  rfl

variable (z s : Counts n) (d : ℕ)

def scoreSpec : Spec Unit where
  pre _ args := ⨆ (ps : ℕ) (cs : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [es.length,d,ps,cs,a,b]⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) *
    Assn.list a (List.ofFn s) * Assn.list b (List.ofFn z)
  post _ args r := ⨆ (ps : ℕ) (cs : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [es.length,d,ps,cs,a,b] ∧ r = 0⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) *
    Assn.list a (List.ofFn s) * Assn.list b (List.ofFn (word z s d es))

@[simp] theorem word_nil : word z s d [] = z := by funext x; simp [word,delta,LGraph.TreeCuts.reroot]

set_option maxHeartbeats 1100000 in
theorem propagate_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : 4*n*n+n < 2^w)
    (hs : ∀ x, s x ≤ n) (hd : d ≤ n) (he : es.length ≤ n)
    (hz : ∀ e ∈ es, z e.1 = offset n ∧ z e.2 = offset n)
    (hp : p.procs[f]? = some propagate) :
    Meets w p f ((scoreSpec es z s d).withCost fun _ _ => 80 * es.length + 20) := by
  have hps := parent_length es
  have hcs := child_length es
  have ha : (List.ofFn s).length = n := List.length_ofFn
  sep_enter
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[es.length,d,ps,cs,a,b,i,q.1,q.2],i ≤ es.length,65*(es.length-i)+5,
     [Assn.list ps (parent es),Assn.list cs (child es),Assn.list a (List.ofFn s),
      Assn.list b (List.ofFn (word z s d (block es i)))]⟩) with ⟨r,t⟩
  · let j := es.length-1-i
    have hj : j < es.length := by unfold j; omega
    let v := word z s d (block es i)
    have hl : (List.ofFn v).length = n := List.length_ofFn
    have hx : (parent es)[j] = es[j].1.val := by simp [parent]
    have hy : (child es)[j] = es[j].2.val := by simp [child]
    have hu : (List.ofFn v)[es[j].1.val] = v es[j].1 := by simp
    have hv : (List.ofFn s)[es[j].2.val] = s es[j].2 := by simp
    obtain ⟨hxz,hyz⟩ := hz _ (List.getElem_mem hj)
    have hlt := (block_le es i).trans_lt (hhi.trans_le he)
    obtain ⟨ht,hmin,hw'⟩ := word_step z s d hd hs _ hlt _ _ hxz hyz
    have hlt₁ := es[j].1.isLt
    have hlt₂ := es[j].2.isLt
    dsimp only [v,j] at hl hx hy hu hv ht hmin hw' hlt₁ hlt₂
    iterate 2 sep_step
    rw [hx] at hx_1
    rw [hy] at hy_1
    subst x_1 y
    sep_run
    rw [hu,hv,block_step es i hhi,hw',← two_mul]
    exact set_word _ _ _
  · sep_run

end GraphicMI.Ram.CentroidRoots.Median
