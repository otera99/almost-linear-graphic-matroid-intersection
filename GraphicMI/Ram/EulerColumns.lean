module

public import GraphicMI.Ram.FlowSegments
public import GraphicMI.Ram.Columns

/-! Read the two endpoint columns out of a block of forward arcs. -/

@[expose] public section
namespace GraphicMI.Ram.Project
open WordRAM WordRAM.Sep WordRAM.Std MinCostFlow

variable (es : List Edge)

theorem at_arc {i j : ℕ} (hi : i < es.length) (hj : j < 15) :
    (arcListWords es)[i*15+j]'(by rw [arcListWords_length]; omega) =
    (arcWords es[i])[j]'(by simpa using hj) := by
  have hu : WordRAM.Std.Uniform 15 (es.map arcWords) := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact arcWords_length _
  have hi' : i < (es.map arcWords).length := by simpa using hi
  have ha := hu.getElem_flatten hi' hj (by rw [hu.length_flatten,List.length_map]; omega)
  have hb : (es.map arcWords)[i] = arcWords es[i] := List.getElem_map _
  have he := congrArg (fun xs : List ℕ => xs[j]?) hb
  rw [List.getElem?_eq_getElem (show j < (es.map arcWords)[i].length by rw [hb,arcWords_length]; exact hj),
    List.getElem?_eq_getElem (show j < (arcWords es[i]).length by simpa using hj)] at he
  simpa only [arcListWords,List.flatMap_def] using ha.trans (Option.some.inj he)

theorem at_tail (i : ℕ) (hi : i < es.length) :
    (arcListWords es)[i*15+2]'(by rw [arcListWords_length]; omega) =
    (es.map Edge.tail)[i]'(by simpa using hi) := by
  rw [at_arc es hi (by decide : 2 < 15),List.getElem_map]
  rfl

theorem at_head (i : ℕ) (hi : i < es.length) :
    (arcListWords es)[i*15+5]'(by rw [arcListWords_length]; omega) =
    (es.map Edge.head)[i]'(by simpa using hi) := by
  rw [at_arc es hi (by decide : 5 < 15),List.getElem_map]
  rfl

wram_def unpack (a,n,src,dst) {
  for i in 0 .. n {
    mem[src + i] := mem[a + (i*15+2)]
    mem[dst + i] := mem[a + (i*15+5)]
  }
  return 0
}

def unpackSpec : Spec (List ℕ × List ℕ) where
  pre := fun (xs,ys) args => ⨆ (a : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [a,es.length,src,dst] ∧ xs.length = es.length ∧ ys.length = es.length⌝ *
    Assn.list a (arcListWords es) * Assn.list src xs * Assn.list dst ys
  post := fun _ args r => ⨆ (a : ℕ) (src : ℕ) (dst : ℕ),
    ⌜args = [a,es.length,src,dst] ∧ r = 0⌝ *
    Assn.list src (es.map Edge.tail) * Assn.list dst (es.map Edge.head)

theorem unpack_meets {p : Program} {w f : ℕ} (hw : 15 < 2^w)
    (hp : p.procs[f]? = some unpack) :
    Meets w p f ((unpackSpec es).withCost fun _ _ => 50 * es.length + 16) := by
  have hlen := arcListWords_length es
  have hx : (es.map Edge.tail).length = es.length := List.length_map _
  have hy : (es.map Edge.head).length = es.length := List.length_map _
  sep_enter ⟨xs,ys⟩
  sep_for fun i => ⟨[a,es.length,src,dst,i], i ≤ es.length, 38 * (es.length-i) + 4,
    [Assn.list a (arcListWords es),
     Assn.list src ((es.map Edge.tail).take i ++ xs.drop i),
     Assn.list dst ((es.map Edge.head).take i ++ ys.drop i)]⟩
  · sep_run
    · exact set_take_append_drop (by omega) (by omega) (at_tail es i hhi).symm
    · exact set_take_append_drop (by omega) (by omega) (at_head es i hhi).symm
  · sep_run
    · exact take_append_drop_eq hx.le h.le
    · exact take_append_drop_eq hy.le h_1.le

end GraphicMI.Ram.Project
