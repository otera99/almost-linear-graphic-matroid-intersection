module

public import GraphicMI.Ram.Demands

/-! The headers and signed zero demands complete the fixed-width input
of the flow subroutine. The field count returned is the exact argument
of the encoder, including when the circulation has no arcs. -/

@[expose] public section
namespace GraphicMI.Ram
open WordRAM WordRAM.Sep MinCostFlow

theorem circulation_fields (n : ℕ) (es : List Edge) :
    Field.rows (fields (circulationRows n es)) =
    [0,0,n,0,0,es.length] ++ (arcListWords es ++ demandRows n) := by
  have hr (t : ℕ) : (Field.raw t).record = [0,0,t] := by
    simp [Field.record,Field.code,Field.val,
      show ∀ x : ℕ, signWord (x : ℤ) = 0 by intro x; simp [signWord]]
  have he : Field.rows (es.flatMap edgeFields) = arcListWords es := by
    induction es with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,Field.rows,List.flatMap_append]
      change arcWords x ++ Field.rows (xs.flatMap edgeFields) = arcWords x ++ arcListWords xs
      rw [ih]
  simp only [fields,circulationRows,Instance.m,Field.rows,List.flatMap_cons,hr,
    List.flatMap_append]
  unfold Field.rows at he
  rw [he]
  rfl

theorem circulation_length (n : ℕ) (es : List Edge) :
    (fields (circulationRows n es)).length = 2 + es.length*5 + n := by
  have h := Field.rows_length (fields (circulationRows n es))
  rw [circulation_fields,List.length_append,List.length_append,arcListWords_length,
    demandRows_length] at h
  simp only [List.length_cons,List.length_nil] at h
  omega

theorem circulation_join (dst n : ℕ) (es : List Edge) :
    Assn.list dst [0,0,n,0,0,es.length] * Assn.list (dst+6) (arcListWords es) *
      Assn.list (dst+6+es.length*15) (demandRows n) =
    Assn.list dst (Field.rows (fields (circulationRows n es))) := by
  rw [circulation_fields,Assn.list_append,Assn.list_append,arcListWords_length,mul_assoc]
  rfl

wram_def wrapFields (dem : ℕ) (dst,n,m) {
  mem[dst+2] := n
  mem[dst+5] := m
  e := dem(dst+6+m*15,n)
  return 2+m*5+n
}

def wrapSpec (w n : ℕ) : Spec (List Edge) where
  pre es args := ⨆ (dst : ℕ),
    ⌜args = [dst,n,es.length] ∧ 15 < 2^w ∧ dst+6+es.length*15+n*3 < 2^w⌝ *
    Assn.free dst 6 * Assn.list (dst+6) (arcListWords es) * Assn.free (dst+6+es.length*15) (n*3)
  post es args r := ⨆ (dst : ℕ),
    ⌜args = [dst,n,es.length] ∧ r = (fields (circulationRows n es)).length⌝ *
    Assn.list dst (Field.rows (fields (circulationRows n es)))

theorem wrapFields_meets {w f dem n : ℕ} {p : Program}
    (hp : p.procs[f]? = some (wrapFields dem)) (hd : p.procs[dem]? = some writeDemands) :
    Meets w p f ((wrapSpec w n).withCost fun _ _ => 35*n+70) := by
  have hdem := writeDemands_meets (w := w) hd
  sep_enter es with hw hfit
  have h0 : Assn.free dst 6 = Assn.list dst [0,0,0,0,0,0] := rfl
  sep_apply h0
  sep_step
  sep_step
  sep_step from n
  have hh := circulation_join dst n es
  sep_apply hh
  have hl := circulation_length n es
  sep_run

end GraphicMI.Ram
