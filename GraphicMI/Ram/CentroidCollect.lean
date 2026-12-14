module

public import GraphicMI.Ram.CentroidMass

/-! Bottom-up mass transfer, one read of each reverse discovery pair. -/

@[expose] public section

namespace GraphicMI.Ram.CentroidRoots.Median

open WordRAM WordRAM.Sep WordRAM.Std

wram_def gather (len,ps,cs,a) {
  for i in 0 .. len {
    x := mem[ps+i]
    y := mem[cs+i]
    mem[a+x] := mem[a+x] + mem[a+y]
  }
  return 0
}

variable {n : ℕ} (s : Counts n) (es : Pairs n)

def gatherSpec : Spec Unit where
  pre _ args := ⨆ (ps : ℕ) (cs : ℕ) (a : ℕ),
    ⌜args = [es.length,ps,cs,a]⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) * Assn.list a (List.ofFn s)
  post _ args r := ⨆ (ps : ℕ) (cs : ℕ) (a : ℕ),
    ⌜args = [es.length,ps,cs,a] ∧ r = 0⌝ *
    Assn.list ps (parent es) * Assn.list cs (child es) * Assn.list a (List.ofFn (sizes s es))

set_option maxHeartbeats 900000 in
theorem gather_meets {p : Program} {w f : ℕ} (hw : 1 < 2^w) (hn : n < 2^w)
    (hc : ∀ x, sizes s es x ≤ n) (hp : p.procs[f]? = some gather) :
    Meets w p f ((gatherSpec s es).withCost fun _ _ => 52 * es.length + 20) := by
  have hps := parent_length es
  have hcs := child_length es
  sep_enter
  sep_for (fun i (q : ℕ × ℕ) =>
    ⟨[es.length,ps,cs,a,i,q.1,q.2],i ≤ es.length,42*(es.length-i)+5,
     [Assn.list ps (parent es),Assn.list cs (child es),
      Assn.list a (List.ofFn (sizes s (es.take i)))]⟩) with ⟨r,t⟩
  · let v := sizes s (es.take i)
    have hl : (List.ofFn v).length = n := List.length_ofFn
    have hx : (parent es)[i] = es[i].1.val := by simp [parent]
    have hy : (child es)[i] = es[i].2.val := by simp [child]
    have hu : (List.ofFn v)[es[i].1.val] = v es[i].1 := by simp
    have hv : (List.ofFn v)[es[i].2.val] = v es[i].2 := by simp
    have hm := (left_part s es (i+1) es[i].1).trans (hc _)
    rw [size_step s es i hhi] at hm
    simp only [merge,Function.update_self] at hm
    dsimp only [v] at hl hu hv
    have hlt₁ := es[i].1.isLt
    have hlt₂ := es[i].2.isLt
    iterate 2 sep_step
    rw [hx] at hx_1
    rw [hy] at hy_1
    subst x_1 y
    sep_run
    rw [hu,hv,size_step s es i hhi]
    exact set_word _ _ _
  · sep_run

end GraphicMI.Ram.CentroidRoots.Median
